from pathlib import Path
for f in Path('.').glob('*.sv'):
 s=f.read_text().replace('[31:0]', '[8*K-1:0]').replace('[3:0]', '[K-1:0]').replace('k < 4;', 'k < K;').replace('32\'d0',"'0").replace("4'd0","'0")
 for m in ('sync_tile_baseline','sync_tile_clockgated','sync_tile_clockgated_tag','sync_tile_gated_core','zdet','dp4_masked','dp4_plain'):
  s=s.replace('module '+m+' (','module '+m+' #(parameter K = 4) (').replace(m+' u',m+' #(.K(K)) u')
 s=s.replace('dp4_', 'dp_')
 if f.name=='asynctile_nrz.sv':
  s=s.replace('four-lane','four- or eight-lane').replace('until every latch has closed.', 'through latch closure and accumulator feedback settling.').replace('module nrz_core #(parameter NZ','module nrz_core #(parameter K = 4, parameter NZ').replace('nrz_core #(.NZ','nrz_core #(.K(K), .NZ')
  for z,hz in [(8,0),(1,2)]:
   s=s.replace(f'parameter NZ = {z}, parameter N = 62, parameter H = 3, parameter HZ = {hz}', 'parameter K = 4, parameter NZ = '+ ('(K == 4 ? 8 : 10)' if z==8 else '1')+',\n                      parameter N = (K == 4 ? 62 : 80), parameter H = (K == 4 ? 54 : 70), parameter HZ = 2')
 if f.name=='sync_tile_clockgated.sv':
  s=s.replace('wire ck_root, ck_v, ck_acc;', '''wire ck_root, ck_v, ck_acc, en_d;
  // Keep the new enable outside the closing aperture of the accumulator clock gate.
  g_buf u_hold_en (.a(en), .y(en_d));''').replace('.en(en),       .gck(ck_acc)', '.en(en_d),     .gck(ck_acc)')
 if f.name=='tile_datapath.sv':
  s=s.replace('Four unsigned','K unsigned').replace('[63:0]','[16*K-1:0]')
  i=s.index('// Per-lane')
  s=s[:i]+'''(* keep_hierarchy *)
module sum9 (input wire [19:0] acc, input wire [127:0] p, output wire [19:0] s);
  assign s = acc + p[15:0] + p[31:16] + p[47:32] + p[63:48]
                 + p[79:64] + p[95:80] + p[111:96] + p[127:112];
endmodule

'''+s[i:]
  for x in 'mp':
   i=s.index('  sum5 u_sum')
   j=s.index('endmodule',i)
   s=s[:i]+f'''  generate if (K == 4) begin : four
    sum5 sum4 (.acc(acc), .m0({x}[15:0]), .m1({x}[31:16]), .m2({x}[47:32]), .m3({x}[63:48]), .s(s));
  end else if (K == 8) begin : eight
    sum9 sum8 (.acc(acc), .p({x}), .s(s));
  end endgenerate
'''+s[j:]
 f.write_text(s)
