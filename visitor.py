import keyword
import os
import sys
from collections import namedtuple
from dataclasses import dataclass
from typing import Final

from jinja2 import Environment, select_autoescape
from omniidl import idlast, idltype, idlutil, main


class PythonVisitor:
    _output_inline: bool
    _extern_stub_pkgs: dict
    _stub_package: str
    _all_factories: bool
    _imported_files: dict
    _outpymodule: str
    _global_module: str

    output: list[str]
    exported_modules: dict[str, bool]

    def __init__(
        self,
        output_inline: bool,
        extern_stub_pkgs: dict,
        stub_package: str,
        all_factories: bool,
        imported_files: dict,
        outpymodule: str,
        global_module: str,
        module_package: str,
    ):
        self._output_inline = output_inline
        self._extern_stub_pkgs = extern_stub_pkgs
        self._stub_package = stub_package
        self._all_factories = all_factories
        self._imported_files = imported_files
        self._outpymodule = outpymodule
        self._global_module = global_module
        self._module_package = module_package

        self.output = []
        self.exported_modules = {}

    @dataclass
    class IDLImport:
        name: str
        filename: str
        alias: str

    def handleImported(self, node: idlast.Decl):
        if node.mainFile() or self._output_inline:
            return False

        filename = output_filename(node.file())
        if filename not in self._imported_files:
            _import = PythonVisitor.IDLImport(
                name=node.file(), filename="", alias=node.file().replace(".idl", "")
            )
            self._imported_files[filename] = True
            ibasename, _ = os.path.splitext(os.path.basename(node.file()))
            if ibasename in self._extern_stub_pkgs:
                ipackage = self._extern_stub_pkgs[ibasename]
                if ipackage:
                    _import.filename = ipackage + "." + filename
                else:
                    _import.filename = filename
            else:
                _import.filename = self._stub_package + filename

            self.output.extend(import_idl_file_template.render(_import=_import))
        return True

    #
    # The global module
    #
    def visitAST(self, node: idlast.AST):
        self.at_module_scope = True
        self.at_global_scope = True
        self.current_scope = ["_0_" + self._global_module]

        decls_in_global_module = False

        for n in node.declarations():
            if not isinstance(n, idlast.Module):
                decls_in_global_module = True
                break

        if decls_in_global_module:
            self.modname = self._global_module
            self.output.extend(
                module_start_template.render(
                    sname=self._global_module,
                    s_sname=skeleton_module_name(self._global_module),
                    filename=node.file(),
                    package=self._module_package,
                ).splitlines(keepends=True)
            )
        else:
            self.modname = self._outpymodule

        for n in node.declarations():
            n.accept(self)

        if decls_in_global_module:
            self.exported_modules[self._global_module] = True
            self.output.extend(
                module_end_template.render(
                    modname=self._outpymodule, sname=self._global_module, package=""
                ).splitlines(keepends=True)
            )

    #
    # Module
    #
    def visitModule(self, node: idlast.Module):
        if self.handleImported(node):
            imodname = dot_name(node.scopedName())
            ibasename, ext = os.path.splitext(os.path.basename(node.file()))

            if ibasename in self._extern_stub_pkgs:
                package = self._extern_stub_pkgs[ibasename]
                if package is None:
                    package = ""
                else:
                    package = package + "."
            else:
                package = self._module_package

            self.output.extend(
                open_imported_module_name_template.render(
                    imodname=imodname,
                    s_imodname=skeleton_module_name(imodname),
                    package=package,
                ).splitlines(keepends=True)
            )

        assert self.at_module_scope

        sname = dot_name(node.scopedName())

        if node.mainFile() or self._output_inline:
            self.output.extend(
                module_start_template.render(
                    sname=sname,
                    s_sname=skeleton_module_name(sname),
                    filename=node.file(),
                    package=self._module_package,
                ).splitlines(keepends=True)
            )

        parentmodname = self.modname
        self.modname = dot_name(node.scopedName())

        ags = self.at_global_scope
        if ags:
            self.current_scope = ["_0_" + node.identifier()]
        else:
            self.current_scope.append(node.identifier())

        self.at_global_scope = 0

        for n in node.definitions():
            n.accept(self)

        if ags:
            self.current_scope = ["_0_" + self._global_module]
        else:
            self.current_scope.pop()
        self.at_global_scope = ags
        self.modname = parentmodname

        if node.mainFile() or self._output_inline:
            self.exported_modules[sname] = True
            if parentmodname == self._outpymodule:
                end_package = ""
            else:
                end_package = self._module_package

            self.output.extend(
                module_end_template.render(
                    modname=parentmodname, sname=sname, package=end_package
                ).splitlines(keepends=True)
            )

    @dataclass
    class IDLInterface:
        @dataclass
        class Callable:
            PydanticArgument = namedtuple(
                "PydanticArgument", ["name", "pydantic_type", "value"]
            )
            name: str
            descriptor: str
            in_parameters: list[str] | None = None
            out_parameters: list[str] | None = None
            exceptions: str | None = None
            options: str = ""
            is_attribute: bool = False
            is_readonly: bool = False
            is_operation: bool = False
            python_arguments_with_type: str = ""
            python_arguments: str = ""
            python_type: str = ""
            return_statement: str = "return result"

        name: str
        repo_id: str
        type_value_kind: str = "tv_objref"
        parent: str = ""
        objref_parents: list[str] | None = None
        skeleton_parents: list[str] | None = None
        skeleton_module_name: str = ""
        is_forward: bool = False
        is_abstract: bool = False
        callables: list[Callable] | None = None
        objref_callables: list[Callable] | None = None
        skeleton_callables: list[Callable] | None = None
        inherits: bool = False

    #
    # Forward interface
    #
    def visitForward(self, node: idlast.Forward):
        if self.handleImported(node):
            return

        assert self.at_module_scope

        interface = PythonVisitor.IDLInterface(
            name=mangle(node.identifier()),
            repo_id=node.repoId(),
            type_value_kind="tv_objref",
            is_forward=True,
        )

        if node.abstract():
            interface.type_value_kind = "tv_abstract_interface"
            interface.abstract = True

        self.output.extend(
            interface_template.render(
                interface=interface,
                module_name=self.modname,
            ).splitlines(keepends=True)
        )

    #
    # Interface
    #
    def visitInterface(self, node: idlast.Interface):
        if self.handleImported(node):
            return

        assert self.at_module_scope

        interface = PythonVisitor.IDLInterface(
            name=mangle(node.identifier()), repo_id=node.repoId(), is_forward=False
        )

        if len(node.inherits()) > 0:
            interface.parent = (
                "("
                + ", ".join(
                    [
                        dot_name(
                            fixup_scoped_name(
                                i.fullDecl().scopedName(), self._global_module
                            )
                        )
                        for i in node.inherits()
                    ]
                )
                + ")"
            )

        if node.abstract():
            interface.type_value_kind = "tv_abstract_interface"
            interface.is_abstract = True

        if len(node.declarations()) > 0:
            self.at_module_scope = False
            self.current_scope.append(node.identifier())

            for d in node.declarations():
                d.accept(self)

            self.current_scope.pop()
            self.at_module_scope = True

        for c in node.callables():
            if not interface.callables:
                interface.callables = []
            if isinstance(c, idlast.Attribute):
                for attribute in c.identifiers():
                    interface.callables.append(
                        PythonVisitor.IDLInterface.Callable(
                            name=attribute,
                            descriptor=typeToDescriptor(c.attrType()),
                            is_attribute=True,
                            is_readonly=c.readonly(),
                            python_type=idl_type_to_python_type(
                                c.attrType(), self.modname
                            ),
                        )
                    )

            else:
                callable = PythonVisitor.IDLInterface.Callable(
                    name=mangle(c.identifier()), descriptor="", is_operation=True
                )
                (
                    callable.in_parameters,
                    callable.out_parameters,
                    callable.exceptions,
                    ctxts,
                    cv,
                ) = operation_to_descriptors(c, self._global_module)

                if cv:
                    ctxts = ctxts or "None"

                if ctxts:
                    callable.options = ", " + ctxts

                if cv:
                    callable.options = callable.options + ", 1"

                (
                    callable.python_arguments_with_type,
                    callable.python_arguments,
                    callable.python_type,
                ) = operation_to_type_list(c, self.modname)

                if (
                    not keyword.iskeyword(callable.python_type)
                    and callable.python_type != "list"
                    and callable.python_type != "bool"
                    and c.returnType().kind() != idltype.tk_enum
                    and c.returnType().kind() != idltype.tk_alias
                ):
                    callable.return_statement = f"result = self._obj.{callable.name}({callable.python_arguments})\nreturn {callable.python_type}.model_validate(result)"
                elif c.returnType().kind() != idltype.tk_enum:
                    callable.return_statement = f"result = self._obj.{callable.name}({callable.python_arguments})\nreturn {callable.python_type}_ta.validate_python(result)"
                else:
                    callable.return_statement = f"return self._obj.{callable.name}({callable.python_arguments})"


                interface.callables.append(callable)

        # Objref class
        if node.inherits():
            interface.objref_parents = []
            for i in node.inherits():
                i = i.fullDecl()
                sn = fixup_scoped_name(i.scopedName(), self._global_module)
                interface.objref_parents.append(
                    dot_name(sn[:-1] + ["_objref_" + sn[-1]])
                )
        else:
            interface.objref_parents = ["CORBA.Object"]

        interface.objref_callables = []

        # Operations and attributes
        for c in node.callables():
            if isinstance(c, idlast.Attribute):
                for attribute in c.identifiers():
                    interface.objref_callables.append(
                        PythonVisitor.IDLInterface.Callable(
                            name=attribute,
                            descriptor="",
                            is_readonly=c.readonly(),
                            is_attribute=True,
                            is_operation=False,
                        )
                    )
            else:  # Operation
                interface.objref_callables.append(
                    PythonVisitor.IDLInterface.Callable(
                        name=mangle(c.identifier()),
                        descriptor=c.identifier(),
                        is_attribute=False,
                        is_operation=True,
                    )
                )

        # for c in getattr(node, "_ami_ops", []):
        #     ami_opname = mangle(c.identifier())
        #
        #     ami_from = c._ami_from
        #     from_ident = ami_from.identifier()
        #
        #     if isinstance(ami_from, idlast.Declarator):
        #         # Attribute
        #         if c._ami_setter:
        #             from_op = "_set_" + from_ident
        #             excep_op = ami_from._ami_set_handler_excep.identifier()
        #         else:
        #             from_op = "_get_" + from_ident
        #             excep_op = ami_from._ami_get_handler_excep.identifier()
        #     else:
        #         from_op = from_ident
        #         excep_op = ami_from._ami_handler_excep.identifier()
        #
        #     send = c.identifier().split("_")[0]
        #     if send == "sendc":
        #         self.output.extend(
        #             objref_ami_sendc_template.render(
        #                 ami_opname=ami_opname,
        #                 opname=mangle(from_op),
        #                 r_opname=from_op,
        #                 excep_name=excep_op,
        #                 ifid=ifid,
        #                 modname=self.modname,
        #             ).splitlines(keepends=True)
        #         )
        #     else:
        #         poller_class = node._ami_poller.identifier()
        #
        #         self.output.extend(
        #             objref_ami_sendp_template.render(
        #                 ami_opname=ami_opname,
        #                 opname=mangle(from_op),
        #                 r_opname=from_op,
        #                 excep_name=excep_op,
        #                 ifid=ifid,
        #                 modname=self.modname,
        #                 poller_class=poller_class,
        #             ).splitlines(keepends=True)
        #         )

        # registerObjRef()

        # Skeleton class
        if node.inherits():
            interface.skeleton_parents = []
            for i in node.inherits():
                i = i.fullDecl()
                fsn = fixup_scoped_name(i.scopedName(), self._global_module)
                dsn = dot_name(fsn)
                ssn = skeleton_module_name(dsn)
                interface.skeleton_parents.append(ssn)
            interface.inherits = True
        else:
            interface.skeleton_parents = ["PortableServer.Servant"]
            interface.inherits = False

        interface.skeleton_module_name = skeleton_module_name(self.modname)

        # Operations and attributes

        for c in node.callables():
            if not interface.skeleton_callables:
                interface.skeleton_callables = []
            if isinstance(c, idlast.Attribute):
                for attr in c.identifiers():
                    interface.skeleton_callables.append(
                        '"_get_'
                        + attr
                        + '": '
                        + "_0_"
                        + self.modname
                        + "."
                        + interface.name
                        + "."
                        + "_d__get_"
                        + attr
                    )

                    if not c.readonly():
                        interface.skeleton_callables.append(
                            '"_set_'
                            + attr
                            + '": '
                            + "_0_"
                            + self.modname
                            + "."
                            + interface.name
                            + "."
                            + "_d__set_"
                            + attr
                        )

            else:  # Operation
                opname = c.identifier()
                m_opname = mangle(opname)

                interface.skeleton_callables.append(
                    '"'
                    + opname
                    + '": '
                    + "_0_"
                    + self.modname
                    + "."
                    + interface.name
                    + "."
                    + "_d_"
                    + m_opname
                )
        self.output.extend(
            interface_template.render(
                interface=interface,
                module_name=self.modname,
                module_package=self._module_package,
            )
        )

    @dataclass
    class IDLConstant:
        name: str
        value: str

    #
    # Constant
    #
    def visitConst(self, node: idlast.Const):
        if self.handleImported(node):
            return

        constant = PythonVisitor.IDLConstant(name=mangle(node.identifier()), value="")

        if self.at_module_scope:
            constant.value = value_to_string(
                node.value(), node.constKind(), self._global_module, []
            )
            constant.name = f"_0_{self.modname}.{constant.name}"
        else:
            constant.value = value_to_string(
                node.value(), node.constKind(), self._global_module, self.current_scope
            )

        self.output.extend(
            constant_template.render(constant=constant).splitlines(keepends=True)
        )

    @dataclass
    class IDLTypedef:
        name: str
        repo_id: str
        type: str
        alias_type: str
        python_type: str
        parent: str | None = None
        is_struct: bool = False
        is_fixed: bool = False

    #
    # Typedef
    #
    def visitTypedef(self, node: idlast.Typedef):
        if self.handleImported(node):
            return

        if node.constrType():
            node.aliasType().decl().accept(self)

        for decl in node.declarators():
            typedef = PythonVisitor.IDLTypedef(
                name=decl.identifier(),
                repo_id=decl.repoId(),
                type="",
                alias_type="",
                python_type="",
            )

            if self.at_module_scope:
                typedef.type = typeAndDeclaratorToDescriptor(node.aliasType(), decl, [])
                typedef.alias_type = typeAndDeclaratorToDescriptor(
                    node.aliasType(), decl, [], 1
                )
                typedef.python_type = idl_type_to_python_type(
                    node.aliasType(), self.modname
                )

                unaliased_type = node.aliasType().unalias()

                if len(decl.sizes()) == 0 and unaliased_type.kind() in [
                    idltype.tk_struct,
                    idltype.tk_union,
                ]:
                    typedef.parent = dot_name(
                        fixup_scoped_name(
                            unaliased_type.decl().scopedName(), self._global_module
                        )
                    )
                    typedef.is_struct = True

                elif (
                    len(decl.sizes()) == 0 and unaliased_type.kind() == idltype.tk_fixed
                ):
                    typedef.is_fixed = True
            else:
                typedef.type = typeAndDeclaratorToDescriptor(
                    node.aliasType(), decl, self.current_scope
                )
                typedef.alias_type = typeAndDeclaratorToDescriptor(
                    node.aliasType(), decl, self.current_scope, 1
                )
                typedef.python_type = idl_type_to_python_type(
                    node.aliasType(), self.modname
                )

                unaliased_type = node.aliasType().unalias()

                if len(decl.sizes()) == 0 and unaliased_type.kind() in [
                    idltype.tk_struct,
                    idltype.tk_union,
                ]:
                    psname = unaliased_type.decl().scopedName()
                    myscope = decl.scopedName()[:-1]

                    # If the struct/union definition is in the same
                    # scope as the typedef, we must use a relative
                    # name to refer to the parent class, since the
                    # enclosing Python class has not yet been fully
                    # defined.

                    if psname[: len(myscope)] == myscope:
                        typedef.parent = dot_name(psname[len(myscope) :])
                    else:
                        typedef.parent = dot_name(
                            fixup_scoped_name(psname, self._global_module)
                        )

                    typedef.is_struct = True

            self.output.extend(
                typedef_template.render(
                    typedef=typedef,
                    module_name=self.modname,
                    at_module_scope=self.at_module_scope,
                ).splitlines(keepends=True)
            )

    @dataclass
    class IDLStruct:
        Member = namedtuple(
            "IDLStructMember",
            (
                "name",
                "descriptor",
                "type",
                "python_type",
                "assignment",
            ),
        )
        name: str
        scoped_name: str
        repo_id: str
        at_module_scope: bool
        module_name: str
        members: list[Member]
        is_recursive: bool = False
        class_name: str = ""

    #
    # Struct
    #
    def visitStruct(self, node: idlast.Struct):
        if self.handleImported(node):
            return

        fscopedName = fixup_scoped_name(node.scopedName(), self._global_module, "")

        struct = PythonVisitor.IDLStruct(
            name=mangle(node.identifier()),
            scoped_name=dot_name(fscopedName),
            repo_id=node.repoId(),
            at_module_scope=self.at_module_scope,
            module_name=self.modname,
            members=[],
            is_recursive=node.recursive(),
            class_name="",
        )

        if node.recursive() and self.at_module_scope:
            struct.scoped_name = dot_name(fscopedName[:-1])

        if node.recursive():
            struct.is_recursive = True

        for member in node.members():
            # Deal with nested declarations
            if member.constrType():
                ams = self.at_module_scope
                self.at_module_scope = False
                self.current_scope.append(node.identifier())

                member.memberType().decl().accept(self)

                self.current_scope.pop()
                self.at_module_scope = ams

            for decl in member.declarators():
                if self.at_module_scope:
                    descriptor = typeAndDeclaratorToDescriptor(
                        member.memberType(), decl, []
                    )
                else:
                    descriptor = typeAndDeclaratorToDescriptor(
                        member.memberType(), decl, self.current_scope
                    )

                struct.members.append(
                    PythonVisitor.IDLStruct.Member(
                        name=mangle(decl.identifier()),
                        descriptor=descriptor,
                        type=idl_type_to_python_type(member.memberType(), self.modname),
                        python_type=idl_type_to_python_type(
                            member.memberType(), self.modname
                        ),
                        assignment=f"{mangle(decl.identifier())}=self.{mangle(decl.identifier())}",
                    )
                )

        self.output.extend(
            struct_template.render(struct=struct, module_name=self.modname).splitlines(
                keepends=True
            )
        )

    @dataclass
    class IDLForwardStruct:
        name: str
        repo_id: str
        module_name: str
        at_module_scope: bool = False

    #
    # Forward struct
    #
    def visitStructForward(self, node):
        if self.handleImported(node):
            return

        struct = PythonVisitor.IDLForwardStruct(
            name=mangle(node.identifier()),
            repo_id=node.repoId(),
            module_name=self.modname,
            at_module_scope=self.at_module_scope,
        )
        self.output.extend(
            forward_struct_template.render(
                struct=struct, module_name=self.modname
            ).splitlines(keepends=True)
        )

    @dataclass
    class IDLException:
        Member = namedtuple("IDLExceptionMember", ("name", "descriptor"))
        name: str
        scoped_name: str
        repo_id: str
        at_module_scope: bool
        module_name: str
        members: list[Member]

    #
    # Exception
    #
    def visitException(self, node):
        if self.handleImported(node):
            return

        exception = PythonVisitor.IDLException(
            name=mangle(node.identifier()),
            scoped_name=dot_name(
                fixup_scoped_name(node.scopedName(), self._global_module, "")
            ),
            repo_id=node.repoId(),
            at_module_scope=self.at_module_scope,
            module_name=self.modname,
            members=[],
        )

        for member in node.members():
            # Deal with nested declarations
            if member.constrType():
                ams = self.at_module_scope
                self.at_module_scope = False
                self.current_scope.append(node.identifier())

                member.memberType().decl().accept(self)

                self.current_scope.pop()
                self.at_module_scope = ams
                self.output.append("")

            for decl in member.declarators():
                if self.at_module_scope:
                    descriptor = typeAndDeclaratorToDescriptor(
                        member.memberType(), decl, []
                    )
                else:
                    descriptor = typeAndDeclaratorToDescriptor(
                        member.memberType(), decl, self.current_scope
                    )

                exception.members.append(
                    PythonVisitor.IDLException.Member(
                        name=mangle(decl.identifier()), descriptor=descriptor
                    )
                )

        self.output.extend(
            exception_template.render(
                exception=exception, module_name=self.modname
            ).splitlines(keepends=True)
        )

    @dataclass
    class IDLUnion:
        name: str
        scoped_name: str
        repo_id: str
        at_module_scope: bool
        module_name: str
        member_to_discriminator: list[str]
        discriminator_to_member: list[str]
        default_member: str
        default_discriminator: str
        members: list[str]
        member_definitions: list[str]
        switch_type: str
        default_position: str
        discriminator_map: list[str]
        python_types: list[str]
        is_forward: bool = False
        is_recursive: bool = False
        class_name: str = ""

    #
    # Union
    #
    def visitUnion(self, node):
        if self.handleImported(node):
            return

        if self.at_module_scope:
            stype = typeToDescriptor(node.switchType(), [])
        else:
            stype = typeToDescriptor(node.switchType(), self.current_scope)

        fscopedName = fixup_scoped_name(node.scopedName(), self._global_module, "")

        union = PythonVisitor.IDLUnion(
            name=mangle(node.identifier()),
            scoped_name=dot_name(fscopedName),
            repo_id=node.repoId(),
            at_module_scope=self.at_module_scope,
            module_name=self.modname,
            member_to_discriminator=[],
            discriminator_to_member=[],
            default_member="None",
            default_discriminator="None",
            members=[],
            member_definitions=[],
            switch_type=stype,
            default_position="-1",
            discriminator_map=[],
            python_types=[],
            is_forward=False,
            is_recursive=node.recursive(),
            class_name=dot_name(fscopedName),
        )

        if union.is_recursive and not self.at_module_scope:
            union.scoped_name = dot_name(fscopedName[:-1])

        if node.constrType():
            ams = self.at_module_scope
            self.at_module_scope = False
            self.current_scope.append(node.identifier())

            node.switchType().decl().accept(self)

            self.current_scope.pop()
            self.at_module_scope = ams

        i = 0
        for case in node.cases():
            # Deal with nested declarations
            if case.constrType():
                ams = self.at_module_scope
                self.at_module_scope = False
                self.current_scope.append(node.identifier())

                case.caseType().decl().accept(self)

                self.current_scope.pop()
                self.at_module_scope = ams

            if self.at_module_scope:
                ctype = typeAndDeclaratorToDescriptor(
                    case.caseType(), case.declarator(), []
                )
            else:
                ctype = typeAndDeclaratorToDescriptor(
                    case.caseType(), case.declarator(), self.current_scope
                )

            cname = mangle(case.declarator().identifier())
            union.python_types.append(idl_type_to_python_type(case.caseType()))

            for label in case.labels():
                if label.default():
                    union.default_member = '"' + cname + '"'
                    union.default_position = str(i)
                    if self.at_module_scope:
                        union.default_discriminator = value_to_string(
                            label.value(), label.labelKind(), self._global_module, []
                        )
                        union.member_definitions.append(
                            "_0_"
                            + self.modname
                            + "._m_"
                            + union.name
                            + "["
                            + union.default_position
                            + "]"
                        )
                    else:
                        union.default = value_to_string(
                            label.value(),
                            label.labelKind(),
                            self._global_module,
                            self.current_scope,
                        )
                        union.member_definitions.append(
                            "_m_" + union.name + "[" + union.default_position + "]"
                        )

                    union.members.append(
                        "("
                        + union.default_discriminator
                        + ', "'
                        + cname
                        + '", '
                        + ctype
                        + ")"
                    )

                else:
                    if self.at_module_scope:
                        slabel = value_to_string(
                            label.value(), label.labelKind(), self._global_module, []
                        )
                    else:
                        slabel = value_to_string(
                            label.value(),
                            label.labelKind(),
                            self._global_module,
                            self.current_scope,
                        )

                    union.member_to_discriminator.append('"' + cname + '": ' + slabel)
                    union.discriminator_to_member.append(slabel + ': "' + cname + '"')

                    union.members.append(
                        "(" + slabel + ', "' + cname + '", ' + ctype + ")"
                    )

                    if self.at_module_scope:
                        union.discriminator_map.append(
                            slabel
                            + ": "
                            + "_0_"
                            + self.modname
                            + "._m_"
                            + union.name
                            + "["
                            + str(i)
                            + "]"
                        )
                    else:
                        union.discriminator_map.append(
                            slabel + ": " + "_m_" + union.name + "[" + str(i) + "]"
                        )
                i = i + 1

        self.output.extend(
            union_template.render(union=union, module_name=self.modname).splitlines(
                keepends=True
            )
        )

    #
    # Forward union
    #
    def visitUnionForward(self, node: idlast.UnionForward):
        if self.handleImported(node):
            return

        union = PythonVisitor.IDLUnion(
            name=mangle(node.identifier()),
            scoped_name="",
            repo_id=node.repoId(),
            at_module_scope=self.at_module_scope,
            module_name=self.modname,
            member_to_discriminator=[],
            discriminator_to_member=[],
            default_member="None",
            default_discriminator="None",
            members=[],
            member_definitions=[],
            switch_type="",
            default_position="-1",
            discriminator_map=[],
            is_forward=True,
            is_recursive=False,
            class_name="",
        )

        self.output.extend(
            union_template.render(union=union, module_name=self.modname).splitlines()
        )

    @dataclass
    class IDLEnum:
        Item = namedtuple("IDLEnumItem", ["name", "mangled_name", "value"])
        name: str
        items: list[Item]

    #
    # Enum
    #
    def visitEnum(self, node: idlast.Enum):
        if self.handleImported(node):
            return

        enum = PythonVisitor.IDLEnum(name=mangle(node.identifier()), items=[])

        i: int = 0
        for item in node.enumerators():
            if self.at_module_scope:
                mangled_name = dot_name(
                    fixup_scoped_name(
                        scoped_name=item.scopedName(),
                        global_module=self._global_module,
                    )
                )
            else:
                mangled_name = mangle(item.identifier())

            enum.items.append(
                PythonVisitor.IDLEnum.Item(
                    name=item.identifier(), mangled_name=mangled_name, value=str(i)
                )
            )

            i = i + 1

        self.output.extend(
            enum_template.render(
                enum=enum,
                at_module_scope=self.at_module_scope,
                repo_id=node.repoId(),
                module_name=self.modname,
            ).splitlines(keepends=True)
        )

    def visitNative(self, node):
        if self.handleImported(node):
            return

        sys.stderr.write(
            main.cmdname
            + ": Warning: ignoring declaration of native "
            + node.identifier()
            + "\n"
        )

    def visitValueForward(self, node: idlast.ValueForward):
        if self.handleImported(node):
            return

        vname = mangle(node.identifier())

        self.output.extend(
            value_forward_at_module_scope_template.render(
                vname=vname,
                repoId=node.repoId(),
                modname=self.modname,
            ).splitlines(keepends=True)
        )

    def visitValueBox(self, node: idlast.ValueBox):
        if self.handleImported(node):
            return

        boxname = mangle(node.identifier())
        boxdesc = typeToDescriptor(node.boxedType())

        self.output.extend(
            valuebox_template.render(
                boxname=boxname,
                repoId=node.repoId(),
                boxdesc=boxdesc,
                modname=self.modname,
            ).splitlines(keepends=True)
        )

    def visitValueAbs(self, node: idlast.ValueAbs):
        if self.handleImported(node):
            return

        vname = mangle(node.identifier())

        fscopedName = fixup_scoped_name(node.scopedName(), self._global_module, "")
        scopedname = dot_name(fscopedName)

        if node.inherits():
            inheritl = []
            for i in node.inherits():
                i = i.fullDecl()
                inheritl.append(
                    dot_name(fixup_scoped_name(i.scopedName(), self._global_module))
                )

            inherits = ", ".join(inheritl)
        else:
            inherits = "_0_CORBA.ValueBase"

        self.output.extend(
            valueabs_class_template.render(
                vname=vname,
                scopedname=scopedname,
                repoId=node.repoId(),
                inherits=inherits,
                modname=self.modname,
            ).splitlines(keepends=True)
        )

        # Declarations within the value
        if len(node.declarations()) > 0:
            self.at_module_scope = False
            self.current_scope.append(node.identifier())

            for d in node.declarations():
                d.accept(self)

            self.current_scope.pop()
            self.at_module_scope = True

        if hasattr(node, "_ami_gen"):
            # This is a poller valuetype generated for AMI, so
            # generate the implementation class

            self.output.extend(
                ami_poller_impl_template.render(vname=vname).splitlines(keepends=True)
            )

            for c in node.callables():
                if isinstance(c._ami_from, idlast.Declarator):
                    opname = "_" + c.identifier()
                else:
                    opname = c.identifier()

                self.output.extend(
                    ami_poller_op_template.render(
                        poller_opname=c.identifier(), opname=opname
                    ).splitlines(keepends=True)
                )

            self.output.extend(
                ami_poller_register_template.render(
                    vname=vname,
                    modname=self.modname,
                    ifname=node._ami_from.identifier(),
                ).splitlines(keepends=True)
            )

        basedesc = "_0_CORBA.tcInternal.tv_null"

        self.output.extend(
            value_descriptor_at_module_scope_template.render(
                vname=vname,
                modifier="_0_CORBA.VM_ABSTRACT",
                tbaseids="None",
                basedesc=basedesc,
                mdescs="",
                modname=self.modname,
            ).splitlines(keepends=True)
        )

    def visitValue(self, node: idlast.Value):
        if self.handleImported(node):
            return

        vname = mangle(node.identifier())

        fscopedName = fixup_scoped_name(node.scopedName(), self._global_module, "")
        scopedname = dot_name(fscopedName)

        if node.inherits():
            inheritl = []
            for i in node.inherits():
                i = i.fullDecl()
                inheritl.append(
                    dot_name(fixup_scoped_name(i.scopedName(), self._global_module))
                )

        else:
            inheritl = ["_0_CORBA.ValueBase"]

        skeleton_opl = []
        for i in node.supports():
            i = i.fullDecl()
            sn = fixup_scoped_name(i.scopedName(), self._global_module)
            sn[0] = sn[0] + "__POA"
            dn = dot_name(sn)
            inheritl.append(dn)
            skeleton_opl.append(dn)

        inherits = ", ".join(inheritl)

        # Go up the chain of inherited interfaces, picking out the
        # state members
        members = []
        ilist = []
        cnode = node

        while 1:
            cin = cnode.inherits()
            if not cin:
                break
            i = cin[0].fullDecl()
            if not isinstance(i, idlast.Value):
                break
            ilist.append(i)
            cnode = i

        ilist.reverse()
        ilist.append(node)

        for i in ilist:
            members.extend(i.statemembers())

        set_argl = []

        for i in range(len(members)):
            member = members[i]
            for d in member.declarators():
                set_argl.append("self.%s = args[%d]" % (mangle(d.identifier()), i))

        if set_argl:
            set_args = "\n            ".join(set_argl)
        else:
            set_args = "pass"

        if len(set_argl) == 1:
            s = ""
        else:
            s = "s"

        self.output.extend(
            value_class_template.render(
                vname=vname,
                scopedname=scopedname,
                repoId=node.repoId(),
                inherits=inherits,
                set_args=set_args,
                arglen=len(set_argl),
                s=s,
                modname=self.modname,
            ).splitlines(keepends=True)
        )

        # Declarations within the value
        if len(node.declarations()) > 0:
            self.at_module_scope = False
            self.current_scope.append(node.identifier())

            for d in node.declarations():
                d.accept(self)

            self.current_scope.pop()
            self.at_module_scope = True
            self.output.append("")

        # Skeleton operation declarations if necessary
        if node.supports():
            self.output.extend(
                skeleton_methodmap_template.render(methodmap="{}").splitlines(
                    keepends=True
                )
            )
            for i in skeleton_opl:
                self.output.extend(
                    skeleton_inheritmap_template.render(inheritclass=i).splitlines(
                        keepends=True
                    )
                )

            self.output.extend(
                skeleton_set_skel_template.render(ifid=vname).splitlines(keepends=True)
            )

        # Register factory if no callables or factories
        register_factory = 1

        if not self._all_factories:
            cnode = node
            while 1:
                if cnode.callables() or cnode.factories() or cnode.supports():
                    register_factory = 0
                    break
                cin = cnode.inherits()
                if not cin:
                    break
                for n in cin:
                    n = n.fullDecl()
                    if not isinstance(n, idlast.Value):
                        register_factory = 0
                        break
                cnode = cin[0].fullDecl()

        if register_factory:
            self.output.extend(
                value_register_factory_template.render(vname=vname).splitlines(
                    keepends=True
                )
            )

        # If value supports some interfaces, output an objref class for it
        if node.supports():
            inheritl = []
            for i in node.supports():
                i = i.fullDecl()
                sn = fixup_scoped_name(i.scopedName(), self._global_module)
                inheritl.append(dot_name(sn[:-1] + ["_objref_" + sn[-1]]))

            inherits = ", ".join(inheritl)

            self.output.extend(
                objref_class_template.render(ifid=vname, inherits=inherits).splitlines(
                    keepends=True
                )
            )

            for inclass in inheritl:
                self.output.extend(
                    objref_inherit_init_template.render(inclass=inclass).splitlines(
                        keepends=True
                    )
                )

            # registerObjRef()
            self.output.extend(
                value_objref_register_template.render(
                    ifid=vname, modname=self.modname
                ).splitlines(keepends=True)
            )

        # Modifier
        if node.custom():
            modifier = "_0_CORBA.VM_CUSTOM"
        elif node.truncatable():
            modifier = "_0_CORBA.VM_TRUNCATABLE"
        else:
            modifier = "_0_CORBA.VM_NONE"

        # Truncatable bases
        tbasel = []
        cnode = node
        while 1:
            cin = cnode.inherits()
            if not cin:
                break
            i = cin[0]
            i = i.fullDecl()
            if not isinstance(i, idlast.Value):
                break
            if cnode.truncatable():
                sn = fixup_scoped_name(i.scopedName(), self._global_module)
                tbasel.append(dot_name(sn) + "._NP_RepositoryId")
            else:
                break
            cnode = i

        if tbasel:
            tbaseids = "(%s._NP_RepositoryId, %s)" % (vname, ", ".join(tbasel))
        else:
            tbaseids = "None"

        basedesc = None
        if node.inherits():
            i = node.inherits()[0].fullDecl()
            if isinstance(i, idlast.Value):
                sn = i.scopedName()[:]
                sn[-1] = "_d_" + sn[-1]
                basedesc = dot_name(fixup_scoped_name(sn, self._global_module))

        if basedesc is None:
            basedesc = "_0_CORBA.tcInternal.tv_null"

        mlist = []
        for m in node.statemembers():
            for d in m.declarators():
                mlist.append('"%s"' % mangle(d.identifier()))
                mlist.append(typeAndDeclaratorToDescriptor(m.memberType(), d, []))
                if m.memberAccess() == 1:
                    mlist.append("_0_CORBA.PRIVATE_MEMBER")
                else:
                    mlist.append("_0_CORBA.PUBLIC_MEMBER")

        mdescs = ", ".join(mlist)
        self.output.extend(
            value_descriptor_at_module_scope_template.render(
                vname=vname,
                modifier=modifier,
                tbaseids=tbaseids,
                basedesc=basedesc,
                mdescs=mdescs,
                modname=self.modname,
            ).splitlines(keepends=True)
        )


try:
    __translate_table = str.maketrans(" -.,", "____")

except AttributeError:
    import string

    __translate_table = string.maketrans(" -.,", "____")


def docstring_const(node: idlast.Decl):
    if (
        isinstance(node, idlast.Const)
        and node.constKind() == idltype.tk_string
        and node.identifier()[-7:] == "__doc__"
    ):
        return node.identifier()[:-7]
    else:
        return None


def output_filename(idlname: str) -> str:
    return os.path.basename(idlname).translate(__translate_table)


def node_id(node):
    if hasattr(node, "identifier"):
        return node.identifier()
    else:
        return None


def docstring_warning(node):
    sys.stderr.write(
        main.cmdname + ": Warning: Constant '" + node.identifier() + "' looks "
        "like a Python docstring, but there is no declaration "
        "named '" + node.identifier()[:-7] + "'.\n"
    )


def operation_to_descriptors(
    op, global_module
) -> tuple[str, str, str, str | None, bool]:
    """Return the descriptors for an operation.

    Returns a tuple containing strings of (in descriptor, out
    descriptor, exception map, context list, contains values)
    """

    indl = []
    outdl = []
    cv = 0

    if op.returnType() is not None and op.returnType().kind() != idltype.tk_void:
        outdl.append(typeToDescriptor(op.returnType()))
        cv = idltype.containsValueType(op.returnType())

    # Make the lists of in and out parameters
    for p in op.parameters():
        if p.is_in():
            indl.append(typeToDescriptor(p.paramType()))
        if p.is_out():
            outdl.append(typeToDescriptor(p.paramType()))

        cv = cv or idltype.containsValueType(p.paramType())

    # Fudge single-item lists so that single item tuples work
    if len(indl) == 1:
        indl.append("")
    if len(outdl) == 1:
        outdl.append("")

    inds = "(" + ", ".join(indl) + ")"
    if op.oneway():
        outds = "None"
    else:
        outds = "(" + ", ".join(outdl) + ")"

    # Exceptions
    excl = []

    for e in op.raises():
        sn = fixup_scoped_name(e.scopedName(), global_module)
        ename = dot_name(sn)
        edesc = dot_name(sn[:-1] + ["_d_" + sn[-1]])
        excl.append(ename + "._NP_RepositoryId: " + edesc)

    if len(excl) > 0:
        excs = "{" + ", ".join(excl) + "}"
    else:
        excs = "None"

    if op.contexts():
        ctxts = "[" + ", ".join(map(repr, op.contexts())) + "]"
    else:
        ctxts = None

    return inds, outds, excs, ctxts, cv


def operation_to_type_list(
    operation: idlast.Operation, global_module: str = ""
) -> tuple[str, str, str]:  # Arguments with type hints, Argument names, return type
    argument_names_with_type = []
    argument_names = []
    return_type = "None"

    if (
        operation.returnType() is not None
        and operation.returnType().kind() != idltype.tk_void
    ):
        return_type = idl_type_to_python_type(
            operation.returnType(), global_module, unwrap_alias=False
        )

    for parameter in operation.parameters():
        if parameter.is_in():
            idl_type = idl_type_to_python_type(parameter.paramType(), global_module)
            if idl_type.startswith("e"):
                argument_names.append(parameter.identifier())
            else:
                argument_names.append(parameter.identifier())
            argument_names_with_type.append(parameter.identifier() + ": " + idl_type)

    return (
        ", ".join(argument_names_with_type) or "",
        ", ".join(argument_names) or "",
        return_type,
    )


TYPE_TO_DESCRIPTOR_MAP: Final[dict[int, str]] = {
    idltype.tk_short: "omniORB.tcInternal.tv_short",
    idltype.tk_long: "omniORB.tcInternal.tv_long",
    idltype.tk_ushort: "omniORB.tcInternal.tv_ushort",
    idltype.tk_ulong: "omniORB.tcInternal.tv_ulong",
    idltype.tk_float: "omniORB.tcInternal.tv_float",
    idltype.tk_double: "omniORB.tcInternal.tv_double",
    idltype.tk_boolean: "omniORB.tcInternal.tv_boolean",
    idltype.tk_char: "omniORB.tcInternal.tv_char",
    idltype.tk_octet: "omniORB.tcInternal.tv_octet",
    idltype.tk_any: "omniORB.tcInternal.tv_any",
    idltype.tk_TypeCode: "omniORB.tcInternal.tv_TypeCode",
    idltype.tk_Principal: "omniORB.tcInternal.tv_Principal",
    idltype.tk_longlong: "omniORB.tcInternal.tv_longlong",
    idltype.tk_ulonglong: "omniORB.tcInternal.tv_ulonglong",
    idltype.tk_wchar: "omniORB.tcInternal.tv_wchar",
}

unsupportedMap = {
    idltype.tk_longdouble: "long double",
}


def typeToDescriptor(tspec, from_scope=[], is_typedef=0):
    if hasattr(tspec, "python_desc"):
        return tspec.python_desc

    if tspec.kind() in TYPE_TO_DESCRIPTOR_MAP:
        tspec.python_desc = TYPE_TO_DESCRIPTOR_MAP[tspec.kind()]
        return tspec.python_desc

    if tspec.kind() in unsupportedMap:
        from src.omniorbpy.omniidl_be.python_pydantic import error_exit

        error_exit(
            "omniORBpy does not support the %s type." % unsupportedMap[tspec.kind()]
        )

    if tspec.kind() == idltype.tk_string:
        ret = "(omniORB.tcInternal.tv_string," + str(tspec.bound()) + ")"

    elif tspec.kind() == idltype.tk_wstring:
        ret = "(omniORB.tcInternal.tv_wstring," + str(tspec.bound()) + ")"

    elif tspec.kind() == idltype.tk_sequence:
        ret = (
            "(omniORB.tcInternal.tv_sequence, "
            + typeToDescriptor(tspec.seqType(), from_scope)
            + ", "
            + str(tspec.bound())
            + ")"
        )

    elif tspec.kind() == idltype.tk_fixed:
        ret = (
            "(omniORB.tcInternal.tv_fixed, "
            + str(tspec.digits())
            + ", "
            + str(tspec.scale())
            + ")"
        )

    elif tspec.kind() == idltype.tk_alias:
        if is_typedef:
            return 'omniORB.typeCodeMapping["%s"]._d' % tspec.decl().repoId()
        else:
            return 'omniORB.typeMapping["%s"]' % tspec.decl().repoId()

    else:
        ret = 'omniORB.typeMapping["%s"]' % tspec.decl().repoId()

    tspec.python_desc = ret
    return ret


def typeAndDeclaratorToDescriptor(tspec, decl, from_scope, is_typedef=0):
    desc = typeToDescriptor(tspec, from_scope, is_typedef)

    if len(decl.sizes()) > 0:
        sizes = decl.sizes()[:]
        sizes.reverse()
        for size in sizes:
            desc = "(omniORB.tcInternal.tv_array, " + desc + ", " + str(size) + ")"
    return desc


def skeleton_module_name(mname: str) -> str:
    """Convert a scoped name string into the corresponding skeleton
    module name. e.g. M1.M2.I -> M1__POA.M2.I"""
    l = mname.split(".")
    l[0] = l[0] + "__POA"
    return ".".join(l)


def dot_name(scoped_name: list[str], our_scope: list[str] | None = None):
    if our_scope is None:
        our_scope = []
    if scoped_name[: len(our_scope)] == our_scope:
        l = [mangle(s) for s in scoped_name[len(our_scope) :]]
    else:
        l = [mangle(s) for s in scoped_name]
    return ".".join(l)


def mangle(name: str) -> str:
    if keyword.iskeyword(name):
        return "_" + name

    # None is a pseudo-keyword that cannot be assigned to.
    if name == "None":
        return "_None"

    return name


def fixup_scoped_name(
    scoped_name: list[str], global_module: str, prefix="_0_"
) -> list[str]:
    """Add a prefix and _GlobalIDL to the front of a ScopedName if necessary"""

    try:
        decl = idlast.findDecl([scoped_name[0]])
    except idlast.DeclNotFound:
        decl = None

    if isinstance(decl, idlast.Module):
        scoped_name = [prefix + mangle(scoped_name[0])] + scoped_name[1:]
    else:
        scoped_name = [prefix + global_module] + scoped_name

    return scoped_name


def value_to_string(val, kind, global_module: str, scope: list[str] | None = None):
    if scope is None:
        scope = []

    if kind == idltype.tk_enum:
        return dot_name(fixup_scoped_name(val.scopedName(), global_module), scope)

    elif kind in [idltype.tk_string, idltype.tk_char]:
        return '"' + idlutil.escapifyString(val) + '"'

    elif kind == idltype.tk_wstring:
        return 'u"' + idlutil.escapifyWString(val) + '"'

    elif kind == idltype.tk_wchar:
        return 'u"' + idlutil.escapifyWString([val]) + '"'

    elif kind == idltype.tk_long and val == -2147483647 - 1:
        return "-2147483647 - 1"

    elif kind in [idltype.tk_float, idltype.tk_double, idltype.tk_longdouble]:
        return idlutil.reprFloat(val)

    elif kind == idltype.tk_fixed:
        return "CORBA.fixed('" + val + "')"

    else:
        return str(val)


_TYPE_KIND_TO_PYTHON_TYPE: dict[int, str] = {
    0: "None",
    1: "None",
    2: "int",
    3: "int",
    4: "int",
    5: "int",
    6: "float",
    7: "float",
    8: "bool",
    9: "str",
    10: "bytes",
    11: "Any",
    12: "Any",
    13: "Any",
    14: "Any",
    15: "Any",
    16: "Any",
    17: "IntEnum",
    18: "str",
    19: "list",
    20: "list",
    21: "Any",
    22: "Any",
    23: "int",
    24: "int",
    25: "float",
    26: "str",
    27: "str",
    28: "float",
    29: "Any",
    30: "Any",
    31: "Any",
    32: "Any",
    33: "Any",
}


def idl_type_to_python_type(
    type: idltype.Type, module_name: str = "", unwrap_alias=True
) -> str:
    scoped_name = type.scopedName() if hasattr(type, "scopedName") else []

    if isinstance(type, (idltype.Base, idltype.String)):
        return _TYPE_KIND_TO_PYTHON_TYPE.get(type.kind())
    elif isinstance(type, idltype.Sequence):
        inner_type = idl_type_to_python_type(
            type.seqType(), module_name, unwrap_alias=False
        )
        return f"list[{inner_type}]"
    elif type.kind() == idltype.tk_alias and unwrap_alias:
        external_type = len(idlutil.pruneScope(scoped_name, [module_name])) > 1
        return (
            ".".join(scoped_name)
            if external_type
            else tk_type_to_python_type(type.unalias().kind())
        )
    elif type.kind() == idltype.tk_objref and "CORBA" not in scoped_name:
        return idlutil.dotName(scoped_name, [module_name]) + "Ref"
    elif type.kind() == idltype.tk_objref:
        return "Any"
    else:
        return idlutil.dotName(scoped_name, [module_name])


def tk_type_to_python_type(kind: int) -> str:
    return _TYPE_KIND_TO_PYTHON_TYPE.get(kind, "NoneType")


env: Environment = Environment(
    autoescape=select_autoescape(default_for_string=False),
    trim_blocks=True,
    lstrip_blocks=True,
    extensions=["jinja2.ext.debug"],
)

enum_template = env.from_string(
    source="""
# enum {{ enum.name }}
{% if at_module_scope %}
{% for item in enum.items %}
_0_{{ module_name }}.{{ item.name }} = omniORB.EnumItem("{{ item.name }}", {{ item.value }})
{% endfor %}
_0_{{ module_name }}.{{ enum.name }} = omniORB.Enum("{{ repo_id }}", ({{ enum.items | map(attribute="mangled_name") | join(", ") }},))

_0_{{ module_name }}._d_{{ enum.name }} = (omniORB.tcInternal.tv_enum, _0_{{ module_name }}.{{ enum.name }}._NP_RepositoryId, "{{ enum.name }}", _0_{{ module_name }}.{{ enum.name }}._items)
_0_{{ module_name }}._tc_{{ enum.name }} = omniORB.tcInternal.createTypeCode(_0_{{ module_name }}._d_{{ enum.name }})
omniORB.registerType(_0_{{ module_name }}.{{ enum.name }}._NP_RepositoryId, _0_{{ module_name }}._d_{{ enum.name }}, _0_{{ module_name }}._tc_{{ enum.name }})

{% else %}
{{ enum.mangled_name }} = omniORB.Enum("{{ repoId }}", ({{ enum.items | join(", ") }}))

{% for item in enum.items %}
{{ item.name }} = omniORB.EnumItem("{{ item.name }}", {{ item.value }})
{% endfor %}

_d_{{ enum.name }}   = (omniORB.tcInternal.tv_enum, {{ enum.name }}._NP_RepositoryId, "{{ enum.name }}", {{ enum.name }}._items)
_tc_{{ enum.name }} = omniORB.tcInternal.createTypeCode(_d_{{ enum.name }})
omniORB.registerType({{ enum.name }}._NP_RepositoryId, _d_{{ enum.name }}, _tc_{{ enum.name }})

{% endif %}

# Pydantic wrapper class for enum {{ enum.name }}
class {{ enum.name }}(IntEnum):
{% for item in enum.items %}
    {{ item.name }} = {{ item.value }}
{% endfor %}

"""
)

typedef_template = env.from_string(
    source="""
{% if not typedef.is_fixed %}
# typedef ... {{ typedef.name }}
class __typedef_{{ typedef.name }}{% if typedef.is_struct %}({{ typedef.parent }}){% endif %}:
    _NP_RepositoryId = "{{ typedef.repo_id }}"
    {% if not typedef.is_struct %}
    def __init__(self, *args, **kw):
        raise RuntimeError("Cannot construct objects of this type.")
    {% endif %}
{% else %}
# typedef ... {{ typedef.name }}
{{ typedef.name }} = omniORB.fixedConstructor("{{ typedef.constructor }})
{% endif %}
{% if at_module_scope %}
_0_{{ module_name }}.{{ typedef.name }} = __typedef_{{ typedef.name }}
_0_{{ module_name }}._d_{{ typedef.name }}   = {{ typedef.type }}
_0_{{ module_name }}._ad_{{ typedef.name }} = (omniORB.tcInternal.tv_alias, __typedef_{{ typedef.name }}._NP_RepositoryId, "{{ typedef.name }}", {{ typedef.alias_type }})
_0_{{ module_name }}._tc_{{ typedef.name }} = omniORB.tcInternal.createTypeCode(_0_{{ module_name }}._ad_{{ typedef.name }})
omniORB.registerType(__typedef_{{ typedef.name }}._NP_RepositoryId, _0_{{ module_name }}._ad_{{ typedef.name }}, _0_{{ module_name }}._tc_{{ typedef.name }})
del __typedef_{{ typedef.name }}

{% else %}
_d_{{ typedef.name }} = __typedef_{{ typedef.type }}
_ad_{{ typedef.name }} = (omniORB.tcInternal.tv_alias, __typedef_{{ typedef.name }}._NP_RepositoryId, "{{ typedef.name }}", {{ typedef.alias_type }})
_tc_{{ typedef.name }} = omniORB.tcInternal.createTypeCode(_ad_{{ typedef.name }})
omniORB.registerType(__typedef_{{ typedef.name }}._NP_RepositoryId, _ad_{{ typedef.name }}, _tc_{{ typedef.name }})

{% endif %}

# Pydantic wrapper class for typedef {{ typedef.name }}
type {{ typedef.name }} = {{ typedef.python_type }}
{{ typedef.name }}_ta = TypeAdapter({{ typedef.name }})

"""
)

module_start_template = env.from_string(
    source="""
#
# Start of module "{{ sname }}"
#
__name__ = "{{ package }}{{ sname }}"
_0_{{ sname }} = omniORB.openModule("{{ package }}{{ sname }}", r"{{ filename }}")
_0_{{ s_sname }} = omniORB.openModule("{{ package }}{{ s_sname }}", r"{{ filename }}")

"""
)

module_end_template = env.from_string(
    source="""
#
# End of module "{{ sname }}"
#
__name__ = "{{ package }}{{ modname }}"

"""
)

ami_poller_impl_template = env.from_string(
    source="""
# Implementation of {{ vname }}
class _impl_{{ vname }} ({{ vname }}, omniORB.ami.PollerImpl):
    def __init__(self, poller):
        omniORB.ami.PollerImpl.__init__(self, poller)

"""
)

ami_poller_op_template = env.from_string(
    source="""
    def {{ poller_opname }}(self, ami_timeout):
        return self._poller.poll("{{ opname }}", ami_timeout)

"""
)

ami_poller_register_template = env.from_string(
    source="""
_0_{{ modname }}._impl_{{ vname }} = _impl_{{ vname }}
omniORB.registerValueFactory({{ vname }}._NP_RepositoryId, _impl_{{ vname }})
del _impl_{{ vname }}

"""
)

import_idl_file_template = env.from_string(
    source="""
# #include "{{ _import.name }}"
import {{ _import.filename }} as {{ _import.alias }}

"""
)

open_imported_module_name_template = env.from_string(
    source="""
_0_{{ imodname }} = omniORB.openModule("{{ package }}{{ imodname }}")
_0_{{ s_imodname }} = omniORB.openModule("{{ package }}{{ s_imodname }}")
"""
)

interface_template = env.from_string(
    source="""
{% if interface.is_forward %}
# forward {% if interface.is_abstract %}abstract {% endif %}interface {{ interface.name }};
_0_{{ module_name }}._d_{{ interface.name }} = (omniORB.tcInternal.{{ interface.type_value_kind }}, "{{ interface.repo_id }}", "{{ interface.name }}")
omniORB.typeMapping["{{ interface.repo_id }}"] = _0_{{ module_name }}._d_{{ interface.name }}

{% else %}
# {% if interface.is_abstract %}abstract {% endif %}interface {{ interface.name }}
_0_{{ module_name }}._d_{{ interface.name }} = (omniORB.tcInternal.{{ interface.type_value_kind }}, "{{ interface.repo_id }}", "{{ interface.name }}")
omniORB.typeMapping["{{ interface.repo_id }}"] = _0_{{ module_name }}._d_{{ interface.name }}
_0_{{ module_name }}.{{ interface.name }} = omniORB.newEmptyClass()

class __interface_{{ interface.name }} {{ inherits }}:
    _NP_RepositoryId = _0_{{ module_name }}._d_{{ interface.name }}[1]

    def __init__(self, *args, **kw):
        raise RuntimeError("Cannot construct objects of this type.")

    _nil = CORBA.Object._nil

_0_{{ module_name }}.{{ interface.name }} = __interface_{{ interface.name }}
_0_{{ module_name }}._tc_{{ interface.name }} = omniORB.tcInternal.createTypeCode(_0_{{ module_name }}._d_{{ interface.name }})
omniORB.registerType(__interface_{{ interface.name }}._NP_RepositoryId, _0_{{ module_name }}._d_{{ interface.name }}, _0_{{ module_name }}._tc_{{ interface.name }})

{% if interface.callables %}
{% for callable in interface.callables %}
{% if loop.first %}
# {{ interface.name }} operations and attributes
{% endif %}
{% if callable.is_attribute %}
__interface_{{ interface.name }}._d__get_{{ callable.name }} = ((),({{ callable.descriptor }},),None)
{% if not callable.is_readonly %}__interface_{{ interface.name }}._d__set_{{ callable.name }} = (({{ callable.descriptor }},),(),None){% endif %}

{% elif callable.is_operation %}
__interface_{{ interface.name }}._d_{{ callable.name }} = ({{ callable.in_parameters }}, {{ callable.out_parameters }}, {{ callable.exceptions }}{{ callable.options }})

{% endif %}
{% endfor %}
{% endif %}

# {{ interface.name }} object reference
class _objref_{{ interface.name }}(CORBA.Object):
    _NP_RepositoryId = _0_{{ module_name }}._d_{{ interface.name }}[1]

    def __init__(self, obj):
{% if interface.objref_parents %}
{% for parent in interface.objref_parents %}
        {{ parent }}.__init__(self, obj)
{% endfor %}
{% else %}
        CORBA.Object.__init__(self, obj)
{% endif %}
{% if interface.objref_callables %}
{% for callable in interface.objref_callables %}
{% if callable.is_attribute %}
    def _get_{{ callable.name }}(self, *args):
        return self._obj.invoke("_get_{{ callable.name }}", _0_{{ module_name }}.{{ interface.name }}._d__get_{{ callable.name }}, args)
{% if not callable.is_readonly %}
    def _set_{{ callable.name }}(self, *args):
        return self._obj.invoke("_set_{{ callable.name }}", _0_{{ module_name }}.{{ interface.name }}._d__set_{{ callable.name }}, args)
    {{ callable.name }} = property(_get_{{ callable.name }}, _set_{{ callable.name }})
{% else %}
    {{ callable.name }} = property(_get_{{ callable.name }})
{% endif %}
{% elif callable.is_operation %}
    def {{ callable.name }}(self, *args):
        return self._obj.invoke("{{ callable.descriptor }}", _0_{{ module_name }}.{{ interface.name }}._d_{{ callable.name }}, args)
{% endif %}
{% endfor %}
{% endif %}
omniORB.registerObjref(_objref_{{ interface.name }}._NP_RepositoryId, _objref_{{ interface.name }})
_0_{{ module_name }}._objref_{{ interface.name }} = _objref_{{ interface.name }}
del __interface_{{ interface.name }}

# {{ interface.name }} skeleton
__name__ = "{{ module_package }}{{ interface.skeleton_module_name }}"
class __skel_{{ interface.name }} ({{ interface.skeleton_parents | join(", ") }}):
    _NP_RepositoryId = _0_{{ module_name }}.{{ interface.name }}._NP_RepositoryId
    
    {% if interface.skeleton_callables %}
    _omni_op_d = { {{ interface.skeleton_callables | join(", ") }} }
    {% endif %}
    {% if interface.inherits and interface.skeleton_parents %}
    {% for parent in interface.skeleton_parents %}
    _omni_op_d.update({{ parent }}._omni_op_d)
    {% endfor %}
    {% endif %}

__skel_{{ interface.name }}._omni_skeleton = __skel_{{ interface.name }}
_0_{{ interface.skeleton_module_name }}.{{ interface.name }} = __skel_{{ interface.name }}
omniORB.registerSkeleton(__skel_{{ interface.name }}._NP_RepositoryId, __skel_{{ interface.name }})
del __skel_{{ interface.name }}

__name__ = "{{ module_package }}{{ module_name }}"

{% endif %}

# Pydantic wrapper classes for interface {{ interface.name }}
class {{ interface.name }}:
    _NP_RepositoryId: ClassVar[str] = "{{ interface.repo_id }}"
    _obj: "{{ interface.name }}Ref"

    def __init__(self, obj: "{{ interface.name }}Ref"):
        self._obj = obj

    @classmethod
    def from_objref(cls, obj: CORBA.Object) -> "{{ interface.name }}":
        narrowed = obj._narrow(_0_{{ module_name }}.{{ interface.name }})
        if narrowed is None:
            raise TypeError("CORBA::Object _narrow failed")
        return cls(narrowed)

    def to_objref(self) -> "{{ interface.name }}Ref":
        return self._obj

    {% if interface.callables %}
    {% for callable in interface.callables %}
    {% if callable.is_attribute %}
    @property
    def {{ callable.name }}(self) -> {{ callable.python_type }}:
        return self._obj.{{ callable.name }}
    {% else %}

    @validate_call
    def {{ callable.name }}(self, {{ callable.python_arguments_with_type }}) -> {{ callable.python_type }}:
        {{ callable.return_statement | indent(8) }}

    {% endif %}
    {% endfor %}
    {% endif %}

class {{ interface.name }}Ref(BaseModel):
    model_config = ConfigDict(frozen=True)
    _NP_RepositoryId: ClassVar[str] = "{{ interface.repo_id }}"
    ior: str

    def resolve(self, orb: CORBA.ORB) -> {{ interface.name }}:
        obj = orb.string_to_object(self.ior)
        return {{ interface.name }}.from_objref(obj)

    @classmethod
    def from_wrapper(cls, wrapper: {{ interface.name }}, orb: CORBA.ORB) -> "{{ interface.name }}Ref":
        return cls(ior=orb.object_to_string(wrapper.to_objref()))
"""
)

objref_ami_sendc_template = env.from_string(
    source="""
    def {{ ami_opname }}(self, ami_handler, *args):
        return self._obj.invoke_sendc("{{ r_opname }}", _0_{{ modname }}.{{ ifid }}._d_{{ opname }}, args, "{{ excep_name }}", ami_handler)
"""
)

objref_ami_sendp_template = env.from_string(
    source="""
    def {{ ami_opname }}(self, *args):
        return _0_{{ modname }}._impl_{{ poller_class }}(self._obj.invoke_sendp("{{ r_opname }}", _0_{{ modname }}.{{ ifid }}._d_{{ opname }}, args, "{{ excep_name }}"))
"""
)

constant_template = env.from_string(
    source="""
{{ constant.name }} = {{ constant.value }}
"""
)

forward_struct_template = env.from_string(
    source="""
{% if struct.at_module_scope %}# Forward struct {{ struct.name }}
_0_{{ module_name }}._d_{{ struct.name }} = (omniORB.tcInternal.tv__indirect, ["{{ struct.repo_id }}"])
omniORB.typeMapping["{{ struct.repo_id }}"] = _0_{{ module_name }}._d_{{ struct.name }}
{% else %}
# Forward struct {{ struct.name }}
_d_{{ struct.name }} = (omniORB.tcInternal.tv__indirect, ["{{ struct.repo_id }}"])
omniORB.typeMapping["{{ struct.repo_id }}"] = _d_{{ struct.name }}
{% endif %}
"""
)

struct_template = env.from_string(
    source="""
{% if struct.is_recursive %}
{% if struct.at_module_scope %}
# Recursive struct {{ struct.name }}
_0_{{ module_name }}._d_{{ struct.name }} = (omniORB.tcInternal.tv__indirect, ["{{ struct.repo_id }}"])
omniORB.typeMapping["{{ struct.repo_id }}"] = _0_{{ module_name }}._d_{{ struct.name }}

{% else %}
# Recursive struct {{ struct.name }}
_d_{{ struct.name }} = (omniORB.tcInternal.tv__indirect, ["{{ struct.repo_id }}"])
_0_{{ struct.scoped_name }}._d_{{ struct.name }} = _d_{{ struct.name }}
omniORB.typeMapping["{{ struct.repo_id }}"] = _d_{{ struct.name }}

{% endif %}
{% else %}
# struct {{ struct.name }}
_0_{{ struct.scoped_name }} = omniORB.newEmptyClass()
class __struct_{{ struct.name }}(omniORB.StructBase):
    _NP_RepositoryId = "{{ struct.repo_id }}"
    {% if not struct.at_module_scope %}
    _NP_ClassName = "__struct_{{ struct.class_name }}"
    {% endif %}
    {% if struct.members | length > 0 %}
    def __init__(self, {{ struct.members | map(attribute="name") | join(", ") }}):
    {% for member in struct.members %}
        self.{{ member.name }} = {{ member.name }}
    {% endfor %}    
    {% endif %}

{% if struct.at_module_scope %}
_0_{{ module_name }}.{{ struct.name }} = __struct_{{ struct.name }}
_0_{{ module_name }}._d_{{ struct.name }} = (omniORB.tcInternal.tv_struct, __struct_{{ struct.name }}, __struct_{{ struct.name }}._NP_RepositoryId, "{{ struct.name }}", {% for member in struct.members %}"{{ member.name }}", {{ member.descriptor }}{% if not loop.last %}, {% endif %}{% endfor %})
_0_{{ module_name }}._tc_{{ struct.name }} = omniORB.tcInternal.createTypeCode(_0_{{ module_name }}._d_{{ struct.name }})
omniORB.registerType(__struct_{{ struct.name }}._NP_RepositoryId, _0_{{ module_name }}._d_{{ struct.name }}, _0_{{ module_name }}._tc_{{ struct.name }})
del __struct_{{ struct.name }}
        
{% else %}
_d_{{ struct.name }} = _0_{{ scope }}._d_{{ struct.name }} = (omniORB.tcInternal.tv_struct, __struct_{{ struct.name }}, __struct_{{ struct.name }}._NP_RepositoryId, "{{ struct.name }}", {{ struct.members | map(attribute="name") | join(", ") }})
_tc_{{ struct.name }} = omniORB.tcInternal.createTypeCode(_d_{{ struct.name }})
omniORB.registerType(__struct_{{ struct.name }}._NP_RepositoryId, _d_{{ struct.name }}, _tc_{{ struct.name }})

_0_{{ module_name }}._d_{{ struct.name }}   = _d_{{ struct.name }}
_0_{{ module_name }}._tc_{{ struct.name }} = _tc_{{ struct.name }}
del __struct_{{ struct.name }}, _d_{{ struct.name }}, _tc_{{ struct.name }}

{% endif %}

# Pydantic wrapper class for struct {{ struct.name }}
class {{ struct.name }}(BaseModel):
    model_config = ConfigDict(from_attributes=True)
    _NP_RepositoryId: ClassVar[str] = "{{ struct.repo_id }}"

    {% if struct.members | length > 0 %}
    {% for member in struct.members %}
    {{ member.name }}: {{ member.python_type }}
    {% endfor %}
    {% endif %}
    
    @model_validator(mode='before')
    @classmethod
    def convert_enumitem_to_intenum(cls, data):
        if hasattr(data, '__dict__'):
            data_dict = {}
            for key in dir(data):
                if not key.startswith('_'):
                    try:
                        data_dict[key] = getattr(data, key)
                    except AttributeError:
                        pass
            data = data_dict
        
        if isinstance(data, dict):
            hints = get_type_hints(cls)
            for field_name, field_type in hints.items():
                if field_name.startswith('_'):
                    continue

                is_enum = False
                try:
                    is_enum = (inspect.isclass(field_type) and 
                              issubclass(field_type, (IntEnum, Enum)))
                except TypeError:
                    pass
                
                if is_enum and field_name in data:
                    value = data[field_name]
                    if isinstance(value, EnumItem):
                        data[field_name] = field_type(value._v)
                    elif isinstance(value, str):
                        data[field_name] = field_type[value]
        
        return data
{% endif %}
"""
)

exception_template = env.from_string(
    source="""
# exception {{ exception.name }}
_0_{{ exception.scoped_name }} = omniORB.newEmptyClass()
class {{ exception.name }} (CORBA.UserException):
    _NP_RepositoryId = "{{ exception.repo_id }}"
    {% if not exception.at_module_scope %}
    _NP_ClassName = "{{ exception.scoped_name }}"
    {% endif %}
    {% if exception.members | length > 0 %}
    def __init__(self, {{ exception.members | map(attribute="name") | join(", ") }}):
        CORBA.UserException.__init__(self, {{ exception.members | map(attribute="name") | join(", ") }})
    {% for member in exception.members %}
        self.{{ member.name }} = {{ member.name }}
    {% endfor %}
    {% endif %}
{% if exception.at_module_scope %}
_0_{{ module_name }}.{{ exception.name }} = {{ exception.name }}
_0_{{ module_name }}._d_{{ exception.name }}   = (omniORB.tcInternal.tv_except, {{ exception.name }}, {{ exception.name }}._NP_RepositoryId, "{{ exception.name }}", {% for member in exception.members %}"{{ member.name }}", {{ member.descriptor }}{% if not loop.last %}, {% endif %}{% endfor %})
_0_{{ module_name }}._tc_{{ exception.name }} = omniORB.tcInternal.createTypeCode(_0_{{ module_name }}._d_{{ exception.name }})
omniORB.registerType({{ exception.name }}._NP_RepositoryId, _0_{{ module_name }}._d_{{ exception.name }}, _0_{{ module_name }}._tc_{{ exception.name }})
{% else %}
_d_{{ exception.name }}   = (omniORB.tcInternal.tv_except, {{ exception.name }}, {{ exception.name }}._NP_RepositoryId, "{{ exception.name }}", {{ exception.members | map(attribute="name") | join(", ") }})
_tc_{{ exception.name }} = omniORB.tcInternal.createTypeCode(_d_{{ exception.name }})
omniORB.registerType({{ exception.name }}._NP_RepositoryId, _d_{{ exception.name }}, _tc_{{ exception.name }})
{% endif %}
"""
)

union_template = env.from_string(
    """
{% if union.is_forward %}
{% if union.at_module_scope %}
# Forward union {{ union.name }}
_0_{{ module_name }}._d_{{ union.name }} = (omniORB.tcInternal.tv__indirect, ["{{ union.repo_id }}"])
omniORB.typeMapping["{{ union.repo_id }}"] = _0_{{ module_name }}._d_{{ union.name }}
{% else %}
# Forward union {{ union.name }}
_d_{{ union.name }} = (omniORB.tcInternal.tv__indirect, ["{{ union.repo_id }}"])
omniORB.typeMapping["{{ union.repo_id }}"] = _d_{{ union.name }}
{% endif %}
{% elif union.is_recursive %}
{% if union.at_module_scope %}
# Recursive union {{ union.name }}
_0_{{ module_name }}._d_{{ union.name }} = (omniORB.tcInternal.tv__indirect, ["{{ union.repo_id }}"])
omniORB.typeMapping["{{ union.repo_id }}"] = _0_{{ module_name }}._d_{{ union.name }}
{% else %}
# Recursive union {{ union.name }}
_d_{{ union.name }} = (omniORB.tcInternal.tv__indirect, ["{{ union.repo_id }}"])
_0_{{ union.scoped_name }}._d_{{ union.name }} = _d_{{ union.name }}
omniORB.typeMapping["{{ union.repo_id }}"] = _d_{{ union.name }} 
{% endif %}
{% else %}
# union {{ union.name }}
_0_{{ union.scoped_name }} = omniORB.newEmptyClass()
class __union_{{ union.name }}(omniORB.Union):
    _NP_RepositoryId = "{{ union.repo_id }}"
    {% if not union.at_module_scope %}
    _NP_ClassName = "{{ union.class_name }}"
    {% endif %}
{% endif %}
{% if union.at_module_scope %}
_0_{{ module_name }}.{{ union.name }} = __union_{{ union.name }}

__union_{{ union.name }}._m_to_d = { {{ union.member_to_discriminator | join(", ") }} }
__union_{{ union.name }}._d_to_m = { {{ union.discriminator_to_member | join(", ") }} }
__union_{{ union.name }}._def_m   = {{ union.default_member }}
__union_{{ union.name }}._def_d   = {{ union.default_discriminator }}

_0_{{ module_name }}._m_{{ union.name }}   = ({{ union.members | join(", ") }},)
_0_{{ module_name }}._d_{{ union.name }}   = (omniORB.tcInternal.tv_union, __union_{{ union.name }}, __union_{{ union.name }}._NP_RepositoryId, "{{ union.name }}", {{ union.switch_type }}, {{ union.default_position }}, _0_{{ module_name }}._m_{{ union.name }}, {{ union.default_member }}, { {{ union.discriminator_map | join(", ") }} })
_0_{{ module_name }}._tc_{{ union.name }} = omniORB.tcInternal.createTypeCode(_0_{{ module_name }}._d_{{ union.name }})
omniORB.registerType(__union_{{ union.name }}._NP_RepositoryId, _0_{{ module_name }}._d_{{ union.name }}, _0_{{ module_name }}._tc_{{ union.name }})
del __union_{{ union.name }}

{% else %}
__union_{{ union.name }}._m_to_d = { {{ union.member_to_discriminator | join(", ") }} }
__union_{{ union.name }}._d_to_m = { {{ union.discriminator_to_member | join(", ") }} }
__union_{{ union.name }}._def_m   = {{ union.default_member }}
__union_{{ union.name }}._def_d   = {{ union.default_discriminator }}

_m_{{ union.name }}   = ({{ union.members | join(", ") }},)
_d_{{ union.name }}   = _0_{{ union.scoped_name }}._d_{{ union.name }} = (omniORB.tcInternal.tv_union, __union_{{ union.name }}, __union_{{ union.name }}._NP_RepositoryId, "{{ union.name }}", {{ union.switch_type }}, {{ union.default_position }}, _m_{{ union.name }}, {{ union.default_member }}, { {{ union.discriminator_map | join(", ") }} })
_tc_{{ union.name }} = omniORB.tcInternal.createTypeCode(_d_{{ union.name }})
omniORB.registerType(__union_{{ union.name }}._NP_RepositoryId, _d_{{ union.name }}, _tc_{{ union.name }})

{% endif %}

# Pydantic wrapper class for union {{ union.name }}
type {{ union.name }} = {{ union.python_types | join(" | ") }}
"""
)

value_forward_at_module_scope_template = env.from_string(
    source="""
# forward valuetype {{ vname }}
_0_{{ modname }}._d_{{ vname }} = (omniORB.tcInternal.tv__indirect, ["{{ repoId }}"])
omniORB.typeMapping["{{ repoId }}"] = _0_{{ modname }}._d_{{ vname }}

"""
)

value_class_template = env.from_string(
    source="""
# valuetype {{ vname }}
_0_{{ modname }}._d_{{ vname }} = (omniORB.tcInternal.tv__indirect, ["{{ repoId }}"])
omniORB.typeMapping["{{ repoId }}"] = _0_{{ modname }}._d_{{ vname }}
_0_{{ modname }}.{{ vname }} = omniORB.newEmptyClass()

class {{ vname }} ({{ inherits }}):
    _NP_RepositoryId = "{{ repoId }}"

    def __init__(self, *args, **kwargs):
        if args:
            if len(args) != {{ arglen }}:
                raise TypeError("{{ vname }}() takes {{ arglen }} argument{{ s }} "
                                "(%d given)" % len(args))
            {{ set_args }}
        if kwargs:
            self.__dict__.update(kwargs)

"""
)

valueabs_class_template = env.from_string(
    source="""
# abstract valuetype {{ vname }}
class {{ vname }} ({{ inherits }}):
    _NP_RepositoryId = "{{ repoId }}"

    def __init__(self, *args, **kwargs):
        raise RuntimeError("Cannot construct objects of this type.")

"""
)

value_register_factory_template = env.from_string(
    source="""
omniORB.registerValueFactory({{ vname }}._NP_RepositoryId, {{ vname }})

"""
)

value_descriptor_at_module_scope_template = env.from_string(
    source="""
_0_{{ modname }}.{{ vname }} = {{ vname }}
_0_{{ modname }}._d_{{ vname }}   = (omniORB.tcInternal.tv_value, {{ vname }}, {{ vname }}._NP_RepositoryId, "{{ vname }}", {{ modifier }}, {{ tbaseids }}, {{ basedesc }}, {{ mdescs }})
_0_{{ modname }}._tc_{{ vname }} = omniORB.tcInternal.createTypeCode(_0_{{ modname }}._d_{{ vname }})
omniORB.registerType({{ vname }}._NP_RepositoryId, _0_{{ modname }}._d_{{ vname }}, _0_{{ modname }}._tc_{{ vname }})
del {{ vname }}

"""
)

value_objref_register_template = env.from_string(
    source="""
omniORB.registerObjref({{ ifid }}._NP_RepositoryId, _objref_{{ ifid }})
_0_{{ modname }}._objref_{{ ifid }} = _objref_{{ ifid }}
del _objref_{{ ifid }}
"""
)

valuebox_template = env.from_string(
    source="""
# valuebox {{ boxname }}
class {{ boxname }}:
    _NP_RepositoryId = "{{ repoId }}"
    def __init__(self, *args, **kw):
        raise RuntimeError("Cannot construct objects of this type.")

_0_{{ modname }}.{{ boxname }} = {{ boxname }}
_0_{{ modname }}._d_{{ boxname }}   = (omniORB.tcInternal.tv_value_box, {{ boxname }}, {{ boxname }}._NP_RepositoryId, "{{ boxname }}", {{ boxdesc }})
_0_{{ modname }}._tc_{{ boxname }} = omniORB.tcInternal.createTypeCode(_0_{{ modname }}._d_{{ boxname }})
omniORB.registerType({{ boxname }}._NP_RepositoryId, _0_{{ modname }}._d_{{ boxname }}, _0_{{ modname }}._tc_{{ boxname }})
omniORB.registerValueFactory({{ boxname }}._NP_RepositoryId, {{ boxname }})
del {{ boxname }}

"""
)
