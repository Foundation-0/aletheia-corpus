// Shared arithmetic for every tile. Each module is mapped once, so all designs use the same gates.
// Four unsigned 8 by 8 products are summed into a 20-bit wrapping accumulator.
(* keep_hierarchy *)
module mul8 (input wire [7:0] a, input wire [7:0] b, output wire [15:0] p);
  assign p = a * b;
endmodule

(* keep_hierarchy *)
module sum5 (input wire [19:0] acc, input wire [15:0] m0, input wire [15:0] m1,
             input wire [15:0] m2, input wire [15:0] m3, output wire [19:0] s);
  assign s = acc + m0 + m1 + m2 + m3;
endmodule

// Per-lane zero detection. A lane is live only if both operands are nonzero.
(* keep_hierarchy *)
module zdet (input wire [31:0] a, input wire [31:0] b, output wire [3:0] nz, output wire tnz);
  genvar k;
  generate for (k = 0; k < 4; k = k + 1) begin : l
    assign nz[k] = (|a[8*k +: 8]) & (|b[8*k +: 8]);
  end endgenerate
  assign tnz = |nz;
endmodule

// Lane masks keep a gated multiplier frozen while its product reads as zero.
module dp4_masked (input wire [31:0] a, input wire [31:0] b, input wire [3:0] v,
                   input wire [19:0] acc, output wire [19:0] s);
  wire [63:0] p, m;
  genvar k;
  generate for (k = 0; k < 4; k = k + 1) begin : l
    mul8 u_mul (.a(a[8*k +: 8]), .b(b[8*k +: 8]), .p(p[16*k +: 16]));
    assign m[16*k +: 16] = p[16*k +: 16] & {16{v[k]}};
  end endgenerate
  sum5 u_sum (.acc(acc), .m0(m[15:0]), .m1(m[31:16]), .m2(m[47:32]), .m3(m[63:48]), .s(s));
endmodule

module dp4_plain (input wire [31:0] a, input wire [31:0] b,
                  input wire [19:0] acc, output wire [19:0] s);
  wire [63:0] p;
  genvar k;
  generate for (k = 0; k < 4; k = k + 1) begin : l
    mul8 u_mul (.a(a[8*k +: 8]), .b(b[8*k +: 8]), .p(p[16*k +: 16]));
  end endgenerate
  sum5 u_sum (.acc(acc), .m0(p[15:0]), .m1(p[31:16]), .m2(p[47:32]), .m3(p[63:48]), .s(s));
endmodule
