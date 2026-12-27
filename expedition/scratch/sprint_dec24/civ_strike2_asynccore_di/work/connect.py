from pathlib import Path
p=Path('di_cca.sv')
s=p.read_text()
for w in (8,16,32,64):
 start=s.index('  di_cca #(.D(',s.index(f'module di_cca{w} '))
 end=s.index('endmodule',start)
 s=s[:start]+f'''`ifdef ASYNCCORE_RX
  di_cca{w}_rx checked (.a(a), .b(b), .s(s), .cout(cout), .done(done));
`else
'''+s[start:end]+'''`endif
'''+s[end:]
s='''// Define ASYNCCORE_RX and read the generated *_rx.sv files to use receiver
// completion. The unguarded local logic is the input to the mapping pass.
'''+s
p.write_text(s)
p=Path('di_mac8.sv')
s=p.read_text()
start=s.index('  // Zero skip:')
end=s.index('endmodule',start)
s=s[:start]+'''`ifdef ASYNCCORE_RX
  // Route the returns from the receiving pins through the mapped completion tree.
  di_mac8_rx checked (.a(a), .b(b), .acc(acc), .acc_next(acc_next), .done(done));
`else
'''+s[start:end]+'''`endif
'''+s[end:]
p.write_text(s)
p=Path('sync_mac8_baseline.sv')
s=p.read_text().replace('    ar <= a;\n    br <= b;\n  end','      ar <= a;\n      br <= b;\n    end')
p.write_text(s)
