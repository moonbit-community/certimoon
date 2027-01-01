// Attribute (`#hol.wat`, `#borrow`, `#owned`) and FFI signature validation.

///|
const HOL_ATTR_NAMESPACE : String = "hol"

///|
fn is_hol_attr_raw(attr : @attribute.Attribute) -> Bool {
  attr.raw.trim().has_prefix("#" + HOL_ATTR_NAMESPACE + ".")
}

///|
fn is_ascii_alpha(c : Char) -> Bool {
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
}

///|
fn is_ascii_digit(c : Char) -> Bool {
  c >= '0' && c <= '9'
}

///|
fn validate_mbt_ident(
  name : String,
  loc : String,
  context : String,
) -> Unit raise LiftError {
  let cs = name.to_array()
  if cs.is_empty() {
    fail_lift(loc, "\{context}: emitted MoonBit identifier cannot be empty")
  }
  let first = cs[0]
  if !((first >= 'a' && first <= 'z') || first == '_') {
    fail_lift(
      loc,
      "\{context}: invalid emitted MoonBit identifier `\{name}` (must start with a lowercase ASCII letter or `_`)",
    )
  }
  for c in cs {
    if !(is_ascii_alpha(c) || is_ascii_digit(c) || c == '_') {
      fail_lift(
        loc,
        "\{context}: invalid emitted MoonBit identifier `\{name}` (only ASCII letters, digits, and `_` are allowed)",
      )
    }
  }
}

///|
fn has_cfg_attr(attrs : @list.List[@attribute.Attribute]) -> Bool {
  for a in attrs {
    if a.raw.trim().has_prefix("#cfg") ||
      a.parsed is Some(Apply({ name: "cfg", .. }, _)) {
      return true
    }
  }
  false
}

///|
/// Reject `#hol.wat` and any unknown/malformed `#hol.*` attribute on items that
/// are not top-level embedded `extern "wasm"` functions. Pure `#hol.spec` /
/// `#hol.rename` attributes on non-WAT declarations are left untouched so
/// `#hol.spec` models and `#hol.wat` kernels can coexist in one package.
fn validate_non_wat_hol_attrs(
  attrs : @list.List[@attribute.Attribute],
  loc : String,
  target_desc : String,
) -> Unit raise LiftError {
  for attr in attrs {
    match attr.parsed {
      Some(Ident(id)) if id.qual == Some(HOL_ATTR_NAMESPACE) =>
        match id.name {
          "wat" =>
            fail_lift(
              loc,
              "`#hol.wat` is only valid on embedded `extern \"wasm\"` functions, not on \{target_desc}",
            )
          "spec" | "rename" => ()
          other =>
            fail_lift(
              loc,
              "unknown attribute `#hol.\{other}` on \{target_desc}",
            )
        }
      Some(Apply(id, _)) if id.qual == Some(HOL_ATTR_NAMESPACE) =>
        match id.name {
          "wat" =>
            fail_lift(
              loc,
              "`#hol.wat` does not accept arguments and is not valid on \{target_desc}",
            )
          "spec" | "rename" => ()
          other =>
            fail_lift(
              loc,
              "unknown attribute `#hol.\{other}` on \{target_desc}",
            )
        }
      _ =>
        if is_hol_attr_raw(attr) {
          fail_lift(
            loc,
            "cannot parse `#hol.*` attribute `\{attr.raw}` on \{target_desc}",
          )
        }
    }
  }
}

///|
/// Parse and validate `#hol.*` attributes on an embedded `extern "wasm"`
/// function, returning `true` iff annotated with bare `#hol.wat`.
fn parse_extern_wasm_hol_attrs(
  attrs : @list.List[@attribute.Attribute],
  loc : String,
  fn_name : String,
) -> Bool raise LiftError {
  let mut has_wat = false
  let mut has_spec = false
  let mut has_rename = false
  for attr in attrs {
    match attr.parsed {
      Some(Ident(id)) if id.qual == Some(HOL_ATTR_NAMESPACE) =>
        match id.name {
          "wat" => {
            if has_wat {
              fail_lift(loc, "duplicate `#hol.wat` attribute on `\{fn_name}`")
            }
            has_wat = true
          }
          "spec" => has_spec = true
          "rename" => has_rename = true
          other =>
            fail_lift(
              loc,
              "unknown attribute `#hol.\{other}` on `extern \"wasm\"` function `\{fn_name}`",
            )
        }
      Some(Apply(id, _)) if id.qual == Some(HOL_ATTR_NAMESPACE) =>
        match id.name {
          "wat" =>
            fail_lift(
              loc,
              "`#hol.wat` on `\{fn_name}` does not accept arguments (use bare `#hol.wat`)",
            )
          "spec" => has_spec = true
          "rename" => has_rename = true
          other =>
            fail_lift(
              loc,
              "unknown attribute `#hol.\{other}` on `extern \"wasm\"` function `\{fn_name}`",
            )
        }
      _ =>
        if is_hol_attr_raw(attr) {
          fail_lift(
            loc,
            "cannot parse `#hol.*` attribute `\{attr.raw}` on `\{fn_name}`",
          )
        }
    }
  }
  if has_wat && has_spec {
    fail_lift(loc, "cannot combine `#hol.wat` with `#hol.spec` on `\{fn_name}`")
  }
  if has_wat && has_rename {
    fail_lift(
      loc,
      "cannot combine `#hol.wat` with `#hol.rename` on `\{fn_name}`",
    )
  }
  if has_spec {
    fail_lift(
      loc,
      "`#hol.spec` is not valid on `extern \"wasm\"` function `\{fn_name}` (use `#hol.wat`)",
    )
  }
  if has_rename {
    fail_lift(
      loc,
      "`#hol.rename` is not valid on `extern \"wasm\"` function `\{fn_name}`",
    )
  }
  has_wat
}

///|
/// Parse `#borrow(...)` and `#owned(...)` ownership annotations into a map
/// from parameter name to `Borrow` / `Owned`.
fn parse_ownership_attrs(
  attrs : @list.List[@attribute.Attribute],
  loc : String,
  fn_name : String,
) -> Map[String, ParamOwnership] raise LiftError {
  let ownership : Map[String, ParamOwnership] = Map([])
  for attr in attrs {
    let raw = attr.raw.trim()
    let is_borrow_raw = raw == "#borrow" || raw.has_prefix("#borrow(")
    let is_owned_raw = raw == "#owned" || raw.has_prefix("#owned(")
    match attr.parsed {
      Some(Apply({ qual: None, name: kind_name, }, props)) if kind_name ==
        "borrow" ||
        kind_name == "owned" => {
        let mode : ParamOwnership = if kind_name == "borrow" {
          Borrow
        } else {
          Owned
        }
        let arr = props.to_array()
        if arr.is_empty() {
          fail_lift(
            loc,
            "`#\{kind_name}(...)` on `\{fn_name}` requires at least one parameter name",
          )
        }
        for prop in arr {
          match prop {
            Expr(Ident({ qual: None, name: param_name, })) => {
              if ownership.get(param_name) is Some(prev) {
                let reason = if prev == mode {
                  "duplicate `#\{kind_name}(\{param_name})`"
                } else {
                  "ambiguous ownership (`#borrow` and `#owned`) on parameter `\{param_name}`"
                }
                fail_lift(loc, "\{reason} on `\{fn_name}`")
              }
              ownership[param_name] = mode
            }
            _ =>
              fail_lift(
                loc,
                "`#\{kind_name}(...)` on `\{fn_name}` expects bare parameter identifiers",
              )
          }
        }
      }
      Some(Ident({ qual: None, name: kind_name, })) if kind_name == "borrow" ||
        kind_name == "owned" =>
        fail_lift(
          loc,
          "`#\{kind_name}` on `\{fn_name}` requires parameter names `#\{kind_name}(param, ...)`",
        )
      _ =>
        if is_borrow_raw || is_owned_raw {
          fail_lift(
            loc,
            "malformed ownership attribute `\{attr.raw}` on `\{fn_name}`",
          )
        }
    }
  }
  ownership
}

///|
priv enum FfiParamKind {
  ScalarVal(String, ValType)
  BufferVal(String)
}

///|
fn classify_ffi_param_type(
  ty : @syntax.Type,
  loc : String,
  fn_name : String,
  param_name : String,
) -> FfiParamKind raise LiftError {
  match ty {
    Name(constr_id={ id: Ident(name~), .. }, tys~, ..) => {
      let args = tys.to_array()
      match (name, args.length()) {
        ("Int", 0)
        | ("Int32", 0)
        | ("UInt", 0)
        | ("Bool", 0)
        | ("Byte", 0)
        | ("Char", 0)
        | ("Int16", 0)
        | ("UInt16", 0) => ScalarVal(name, I32)
        ("Int64", 0) | ("UInt64", 0) => ScalarVal(name, I64)
        ("Float", 0) => ScalarVal("Float", F32)
        ("Double", 0) => ScalarVal("Double", F64)
        ("V128", 0) => ScalarVal("V128", V128)
        ("Bytes", 0) => BufferVal("Bytes")
        ("FixedArray", 1) =>
          match args[0] {
            Name(constr_id={ id: Ident(name="Byte"), .. }, tys=inner, ..) if inner.is_empty() =>
              BufferVal("FixedArray[Byte]")
            _ =>
              fail_lift(
                loc,
                "unsupported `FixedArray` element type on parameter `\{param_name}` of `\{fn_name}` (expected `FixedArray[Byte]`)",
              )
          }
        ("Array", _) | ("BytesView", _) | ("String", _) =>
          fail_lift(
            loc,
            "unsupported managed parameter type `\{name}` on parameter `\{param_name}` of `\{fn_name}` (expected `Bytes` or `FixedArray[Byte]`)",
          )
        _ =>
          fail_lift(
            loc,
            "unsupported FFI parameter type `\{name}` on parameter `\{param_name}` of `\{fn_name}`",
          )
      }
    }
    Name(constr_id={ id: Dot(pkg="simd", id="V128"), .. }, tys~, ..) if tys.is_empty() =>
      ScalarVal("@simd.V128", V128)
    _ =>
      fail_lift(
        loc,
        "unsupported FFI parameter type on parameter `\{param_name}` of `\{fn_name}`",
      )
  }
}

///|
fn classify_ffi_return_type(
  ret_ty : @syntax.Type?,
  loc : String,
  fn_name : String,
) -> (String, Array[ValType]) raise LiftError {
  match ret_ty {
    None => ("Unit", [])
    Some(Name(constr_id={ id: Ident(name~), .. }, tys~, ..)) if tys.is_empty() =>
      match name {
        "Unit" => ("Unit", [])
        "Int"
        | "Int32"
        | "UInt"
        | "Bool"
        | "Byte"
        | "Char"
        | "Int16"
        | "UInt16" => (name, [I32])
        "Int64" | "UInt64" => (name, [I64])
        "Float" => ("Float", [F32])
        "Double" => ("Double", [F64])
        "V128" => ("V128", [V128])
        _ =>
          fail_lift(
            loc,
            "unsupported FFI return type `\{name}` on `\{fn_name}`",
          )
      }
    Some(Name(constr_id={ id: Dot(pkg="simd", id="V128"), .. }, tys~, ..)) if tys.is_empty() =>
      ("@simd.V128", [V128])
    Some(_) => fail_lift(loc, "unsupported FFI return type on `\{fn_name}`")
  }
}

///|
/// Validate all parameters and ownership annotations of a lifted `extern "wasm"`
/// declaration.
fn validate_ffi_signature(
  fun_decl : @syntax.FunDecl,
  loc : String,
) -> (Array[ParamInfo], String, Array[ValType]) raise LiftError {
  let fn_name = fun_decl.name.name
  if has_cfg_attr(fun_decl.attrs) {
    fail_lift(
      loc,
      "`#cfg` conditional `extern \"wasm\"` function `\{fn_name}` is not supported",
    )
  }
  if !fun_decl.quantifiers.is_empty() {
    fail_lift(
      loc,
      "generic `extern \"wasm\"` function `\{fn_name}` is not supported",
    )
  }
  if fun_decl.is_async is Some(_) {
    fail_lift(
      loc,
      "`async extern \"wasm\"` function `\{fn_name}` is not supported",
    )
  }
  match fun_decl.error_type {
    NoErrorType | Noraise(_) => ()
    _ =>
      fail_lift(
        loc,
        "error-raising `extern \"wasm\"` function `\{fn_name}` is not supported",
      )
  }
  let ownership_map = parse_ownership_attrs(fun_decl.attrs, loc, fn_name)
  let seen_params : Map[String, Bool] = Map([])
  let params : Array[ParamInfo] = []
  match fun_decl.decl_params {
    None => ()
    Some(plist) =>
      for p in plist {
        match p {
          Positional(binder~, ty=Some(ty)) => {
            let pname = binder.name
            seen_params[pname] = true
            match classify_ffi_param_type(ty, loc, fn_name, pname) {
              ScalarVal(mbt_ty, wasm_ty) => {
                if ownership_map.get(pname) is Some(own) {
                  let attr_n = if own == Borrow { "#borrow" } else { "#owned" }
                  fail_lift(
                    loc,
                    "`\{attr_n}(\{pname})` is not valid on scalar parameter `\{pname} : \{mbt_ty}` of `\{fn_name}`",
                  )
                }
                params.push({ name: pname, mbt_ty, wasm_ty, ownership: Scalar, })
              }
              BufferVal(mbt_ty) =>
                match ownership_map.get(pname) {
                  Some(own) =>
                    params.push({
                      name: pname,
                      mbt_ty,
                      wasm_ty: I32,
                      ownership: own,
                    })
                  None =>
                    fail_lift(
                      loc,
                      "missing explicit `#borrow(\{pname})` or `#owned(\{pname})` annotation on buffer parameter `\{pname} : \{mbt_ty}` of `\{fn_name}`",
                    )
                }
            }
          }
          Positional(binder~, ty=None) =>
            fail_lift(
              loc,
              "missing type annotation on parameter `\{binder.name}` of `\{fn_name}`",
            )
          DiscardPositional(ty~, ..) =>
            match ty {
              Some(t) =>
                match classify_ffi_param_type(t, loc, fn_name, "_") {
                  ScalarVal(mbt_ty, wasm_ty) =>
                    params.push({
                      name: "_",
                      mbt_ty,
                      wasm_ty,
                      ownership: Scalar,
                    })
                  BufferVal(mbt_ty) =>
                    fail_lift(
                      loc,
                      "unnamed buffer parameter `_ : \{mbt_ty}` on `\{fn_name}` cannot carry `#borrow` / `#owned` ownership",
                    )
                }
              None =>
                fail_lift(
                  loc,
                  "missing type annotation on `_` parameter of `\{fn_name}`",
                )
            }
          Labelled(binder~, ..)
          | Optional(binder~, ..)
          | QuestionOptional(binder~, ..) =>
            fail_lift(
              loc,
              "labelled or optional parameter `\{binder.name}` on `extern \"wasm\"` function `\{fn_name}` is not supported",
            )
        }
      }
  }
  for owned_param, own in ownership_map {
    if !seen_params.contains(owned_param) {
      let attr_n = if own == Borrow { "#borrow" } else { "#owned" }
      fail_lift(
        loc,
        "`\{attr_n}(\{owned_param})` on `\{fn_name}` refers to unknown parameter `\{owned_param}`",
      )
    }
  }
  let (ret_mbt_ty, ret_wasm_tys) = classify_ffi_return_type(
    fun_decl.return_type,
    loc,
    fn_name,
  )
  (params, ret_mbt_ty, ret_wasm_tys)
}
