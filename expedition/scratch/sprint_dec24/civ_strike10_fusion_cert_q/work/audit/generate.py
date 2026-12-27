from pathlib import Path
p=Path("fusion_cert_engine.py")
s=p.read_text()
i=s.index('    # The nominal case')
j=s.index('    statement = {',i)
s=s[:i]+'''    # A single failure bounds the connected interval of safe starts.
    # Do not infer monotonicity of eventual contact from the initial z.
    words = escape(flow, out, out, row, edges)
    if words is None:
        raise Unproved("escape start does not escape")
    above = [{"from_m": out, "to_m": out, "steps": words}]
'''+s[j:]
s=s.replace('"escape_through_m": top,','"escape_through_m": out,')
s=s.replace('    """Largest displacement any voltage-limited control can hold, and its row."""','    """Necessary upper bound for avoiding contact from the positive z axis."""')
s=s.replace('"version": "1"','"version": "2"')
s=s.replace('"coil_time_s": COIL},','"coil_time_s": COIL, "disturbance_m_per_s": Q(0)},')
s=s.replace('    return statement, proof','''    statement["replay"] = {"linear_steps": len(words), "saturated_steps": len(path),
                           "linear_end_s": Q(len(words), 128), "saturated_end_s": clock}
    return statement, proof''')
s=s.replace('    return statement, {"basin_shape"', '''    statement["replay"] = {"safe_steps": sum(len(t["steps"].split()) for t in below),
                           "escape_steps": len(words.split())}
    return statement, {"basin_shape"''')
s=s.replace('    return statement, {"inner"', '''    statement["replay"] = {"entry_steps": steps, "entry_end_s": Q(steps, 2**exponent)}
    return statement, {"inner"''')
s=s.replace('        body = json.dumps', '''        law = "clipped_lqr"
        if name == "linear_blindness":
            law = "unlimited_vs_clipped_lqr"
        elif name == "recovery_upgrade":
            law = "full_then_capture_then_baseline"
        statement["scope"] = {"model": "continuous_shielded_pf", "policy": law,
                              "axis_w_m": "0", "axis_x_m": "0"}
        body = json.dumps''')
p.write_text(s)
