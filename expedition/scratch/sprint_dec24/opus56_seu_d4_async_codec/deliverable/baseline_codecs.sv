// baseline_codecs.sv -- textbook byte codes, used with the same sender/receiver pipeline for a like-for-like gate count.
// 18 wires, 9 transitions, d = 4: dual-rail plus a dual-rail parity bit.
module drp18_enc (input logic [7:0] d, output logic [17:0] m);
  assign m = {^d, d, ~^d, ~d};
endmodule
module drp18_dec (input logic [17:0] x, output logic [7:0] d, output logic ok);
  assign d  = x[16:9];
  assign ok = (&(x[17:9] ^ x[8:0])) & ~(^x[17:9]);
endmodule
// 20 wires, 5 transitions, d = 4: four 1-of-4 symbols plus one 1-of-4 XOR parity symbol.
module q20_enc (input logic [7:0] d, output logic [19:0] m);
  logic [9:0] v;
  assign v = {d[1:0] ^ d[3:2] ^ d[5:4] ^ d[7:6], d};
  for (genvar g = 0; g < 5; g++) begin : G
    assign m[4*g +: 4] = {v[2*g+1] & v[2*g], v[2*g+1] & ~v[2*g], ~v[2*g+1] & v[2*g], ~v[2*g+1] & ~v[2*g]};
  end
endmodule
module q20_dec (input logic [19:0] x, output logic [7:0] d, output logic ok);
  logic [9:0] v; logic [4:0] one;
  for (genvar g = 0; g < 5; g++) begin : G
    logic [3:0] y;
    assign y = x[4*g +: 4];
    assign v[2*g]   = y[1] | y[3];
    assign v[2*g+1] = y[2] | y[3];
    assign one[g]   = (y[0] ^ y[1] ^ y[2] ^ y[3]) & ~(y[0] & y[1]) & ~(y[2] & y[3]);
  end
  assign d  = v[7:0];
  assign ok = (&one) & ~(|(v[1:0] ^ v[3:2] ^ v[5:4] ^ v[7:6] ^ v[9:8]));
endmodule
// 16 wires, 8 transitions, d = 2: plain dual-rail.
module dr16_enc (input logic [7:0] d, output logic [15:0] m);
  assign m = {d, ~d};
endmodule
module dr16_dec (input logic [15:0] x, output logic [7:0] d, output logic ok);
  assign d  = x[15:8];
  assign ok = &(x[15:8] ^ x[7:0]);
endmodule
