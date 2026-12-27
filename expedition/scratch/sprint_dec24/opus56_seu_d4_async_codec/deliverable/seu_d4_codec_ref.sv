// seu_d4_codec_ref.sv -- distance-4, constant-weight-6, delay-insensitive byte link with a pulse-hardened receiver.
//
//   CODE = 15  IQ15   15 wires, 6 transitions/byte, d = 4   (reference design)
//   CODE = 16  IQ16   16 wires, 6 transitions/byte, d = 4   (fewest gates)
//   CODE = 14  PSL14  14 wires, 6 transitions/byte, d = 4   (fewest wires; table logic, file psl14_codec.sv)
//   CODE = 18, 20, 8  textbook baselines, file baseline_codecs.sv
//
// Link: 2-phase. A word is sent by toggling the 6 wires of its codeword; the ack wire toggles once per word.
//
// Relative-timing contract (everything else, including all wire delays, is unconstrained):
//   T1  hit must be high for T1 before `lock` closes the capture latches (quiet window).
//   T2  must exceed: capture latch close + checker settling. Then valid_o is never a runt.
//   en falls (1 gate) before the capture latches reopen (6 gates).

// Library delay macro: y rises T after `a` has been high WITHOUT interruption, and falls at once with `a`.
// (Asymmetric delay element, e.g. a chain of AND gates that share input a.)
(* blackbox *)
module seu_rise_delay #(parameter int T = 100) (input logic a, output logic y);
endmodule

// ---------------------------------------------------------------- IQ16: four groups of 4 wires
// Group g carries symbol v_g as 1-of-4; v0^v1^v2^v3 = 0; the group named by d[7:6] is inverted (3-of-4).
module iq16_enc (input logic [7:0] d, output logic [15:0] m);
  logic [7:0] v;
  assign v = {d[1:0] ^ d[3:2] ^ d[5:4], d[5:0]};
  for (genvar g = 0; g < 4; g++) begin : G
    logic a, b;
    assign a = v[2*g];
    assign b = v[2*g+1];
    assign m[4*g +: 4] = {a & b, ~a & b, a & ~b, ~a & ~b} ^ {4{d[7:6] == g}};
  end
endmodule

// sym: position of the odd wire out (weight 1 or 3), or the slope of an affine word (weight 2)
module quad_rx (input logic [3:0] y, output logic [1:0] sym, output logic odd, output logic inv);
  assign sym = {y[2] ^ y[3], y[1] ^ y[3]};
  assign odd = y[0] ^ y[1] ^ sym[1];
  assign inv = (y[0] & y[1]) | (y[2] & y[3]);
endmodule

module iq16_dec (input logic [15:0] x, output logic [7:0] d, output logic ok);
  logic [3:0] odd, inv; logic [7:0] v; logic p1, p0, one;
  for (genvar g = 0; g < 4; g++) begin : G
    quad_rx u (.y(x[4*g +: 4]), .sym(v[2*g +: 2]), .odd(odd[g]), .inv(inv[g]));
  end
  assign p1  = inv[2] | inv[3];
  assign p0  = inv[1] | inv[3];
  assign one = (inv[0] ^ inv[1] ^ p1) & ~(inv[0] & inv[1]) & ~(inv[2] & inv[3]);   // exactly one inverted group
  assign d   = {p1, p0, v[5:0]};
  assign ok  = (&odd) & one & ~(|(v[1:0] ^ v[3:2] ^ v[5:4] ^ v[7:6]));
endmodule

// ---------------------------------------------------------------- IQ15: groups of 4, 4, 4, 3 wires
// Wire 12 of IQ16 is deleted. 160 IQ16 words never use it (every group has odd weight). The other 96 words have
// even weight in every group: three groups hold affine words s ^ u.j with slopes u = {1,2,3} in some order
// (u XORs to 0), and the fourth group is empty.
module iq15_enc (input logic [7:0] d, output logic [14:0] m);
  logic [1:0] t, q, r, wa, wb, y, z, ub, uc, ud; logic t3, odd, ev, e0, e1; logic [7:0] v, u; logic [3:0] s; logic [15:0] w;
  assign {t, q} = d[7:4];
  assign t3  = &t;
  assign odd = t3 ^ (|q);                           // family select: 160 odd words, 96 even words
  assign ev  = ~odd;
  assign v   = {q, d[1:0] ^ d[3:2] ^ q, d[3:0]};    // odd family: four symbols that XOR to 0
  assign r   = (~t ^ q) & {2{ev}};                  // even family: nonzero slope of group 0; 0 switches the slopes off
  assign wa  = {r[1] ^ r[0], r[1]};                 // GF(4): w * r
  assign wb  = {r[0], r[1] ^ r[0]};                 // GF(4): w^2 * r
  assign y   = t3 ? wb : wa;
  assign z   = r ^ y;                               // the third slope: 1 + w + w^2 = 0
  assign e0  = ~d[3];                               // group 3 empty; else group 1 (e1) or group 2 is empty
  assign e1  = d[3] & d[2];
  assign ub  = y & {2{~e1}};
  assign ud  = z & {2{d[3]}};
  assign uc  = r ^ ub ^ ud;                         // slopes XOR to 0
  assign u   = {ud, uc, ub, r};
  assign s   = {1'b0, (e0 & d[2]) | (e1 & d[1]), d[1] & ~e1, d[0]} & {4{ev}};
  for (genvar g = 0; g < 4; g++) begin : G
    logic a1, a0, b, c;
    assign a1 = v[2*g] & odd;
    assign a0 = ~v[2*g] & odd;
    assign b  = v[2*g+1];
    assign c  = s[g] | (odd & (t == g));            // complement the group
    assign w[4*g +: 4] = {4{c}} ^ ({a1 & b, a0 & b, a1 & ~b, a0 & ~b} | {u[2*g+1] ^ u[2*g], u[2*g+1], u[2*g], 1'b0});
  end
  assign m = {w[15:13], w[11:0]};
endmodule

module iq15_dec (input logic [14:0] x, output logic [7:0] d, output logic ok);
  logic [15:0] w; logic [3:0] odd, inv, z; logic [7:0] v; logic p1, p0, one, same, even_ok, t3; logic [1:0] r, y;
  assign w = {x[14:12], 1'b0, x[11:0]};
  for (genvar g = 0; g < 4; g++) begin : G
    quad_rx u (.y(w[4*g +: 4]), .sym(v[2*g +: 2]), .odd(odd[g]), .inv(inv[g]));
    assign z[g] = ~(v[2*g] | v[2*g+1]);
  end
  assign same = ~((odd[0] ^ odd[1]) | (odd[0] ^ odd[2]) | (odd[0] ^ odd[3]));
  assign p1   = inv[2] | inv[3];
  assign p0   = inv[1] | inv[3];
  assign one  = (inv[0] ^ inv[1] ^ p1) & ~(inv[0] & inv[1]) & ~(inv[2] & inv[3]);
  assign even_ok = ~z[0] & ((z[1] & ~z[2] & ~z[3] & ~w[4]) | (~z[1] & z[2] & ~z[3] & ~w[8]) | (~z[1] & ~z[2] & z[3]));
  assign ok   = same & ~(|(v[1:0] ^ v[3:2] ^ v[5:4] ^ v[7:6])) & (odd[0] ? one : even_ok);
  assign r    = {v[0], v[1]};
  assign y    = z[1] ? {v[4], v[5]} : {v[2], v[3]};
  assign t3   = (y[0] == (r[1] ^ r[0])) & (y[1] == r[0]);
  assign d    = odd[0] ? {p1, p0, v[7:6], v[3:0]}
                       : {t3 ? 2'b11 : ~r, t3 ? r : 2'b00, ~z[3], z[3] ? w[8] : z[1], z[1] ? w[8] : w[4], w[0]};
endmodule

module code_enc #(parameter int CODE = 15, parameter int N = 15) (input logic [7:0] d, output logic [N-1:0] m);
  if      (CODE == 15) begin : c iq15_enc  u (.d(d), .m(m)); end
  else if (CODE == 16) begin : c iq16_enc  u (.d(d), .m(m)); end
  else if (CODE == 14) begin : c psl14_enc u (.d(d), .m(m)); end
  else if (CODE == 18) begin : c drp18_enc u (.d(d), .m(m)); end
  else if (CODE == 20) begin : c q20_enc   u (.d(d), .m(m)); end
  else                 begin : c dr16_enc  u (.d(d), .m(m)); end
endmodule

module code_dec #(parameter int CODE = 15, parameter int N = 15) (input logic [N-1:0] x, output logic [7:0] d, output logic ok);
  if      (CODE == 15) begin : c iq15_dec  u (.x(x), .d(d), .ok(ok)); end
  else if (CODE == 16) begin : c iq16_dec  u (.x(x), .d(d), .ok(ok)); end
  else if (CODE == 14) begin : c psl14_dec u (.x(x), .d(d), .ok(ok)); end
  else if (CODE == 18) begin : c drp18_dec u (.x(x), .d(d), .ok(ok)); end
  else if (CODE == 20) begin : c q20_dec   u (.x(x), .d(d), .ok(ok)); end
  else                 begin : c dr16_dec  u (.x(x), .d(d), .ok(ok)); end
endmodule

// ---------------------------------------------------------------- sender: 4-phase bundled byte in, 2-phase wires out
module seu_d4_encoder #(parameter int CODE = 15, parameter int N = 15) (
  input  logic         rst_n,
  input  logic [7:0]   data_i,
  input  logic         req_i,
  output logic         src_ack_o,
  output logic [N-1:0] wire_o,
  input  logic         link_ack_i
);
  logic [N-1:0] mask;
  logic phase, idle;
  (* keep *) logic fire;
  code_enc #(.CODE(CODE), .N(N)) u_enc (.d(data_i), .m(mask));
  assign idle = ~(phase ^ link_ack_i);
  assign fire = rst_n & req_i & (idle | fire);      // generalized C-element: set req & idle, reset ~req
  always_ff @(posedge fire or negedge rst_n)
    if (!rst_n) begin
      wire_o <= '0;
      phase  <= 1'b0;
    end else begin
      wire_o <= wire_o ^ mask;
      phase  <= ~phase;
    end
  assign src_ack_o = fire;
endmodule

// ---------------------------------------------------------------- receiver: 2-phase wires in, 4-phase bundled byte out
// The live wires reach exactly one place: the D pins of the `cap` latches.
//   1. cap is transparent. hit = "cap ^ prev is a codeword". An upset only makes hit fall; when it ends, hit returns.
//   2. hit high for T1 -> lock: cap closes. From here on no wire can influence anything.
//   3. If a pulse was caught while closing, hit falls, lock falls, cap reopens and the search restarts (self-healing).
//   4. lock & hit high for T2 -> valid_o. The word was re-checked while frozen, so valid_o is clean and stays high.
//   5. valid_o & ready_i -> tok. prev copies the frozen cap until they are equal; then prev closes, tok falls
//      (ready_i low), cap reopens and the ack toggles.
// Consumer: read data_o while valid_o is high, raise ready_i, wait for valid_o low, drop ready_i.
module seu_d4_decoder #(parameter int CODE = 15, parameter int N = 15, parameter int T1 = 100, parameter int T2 = 100) (
  input  logic         rst_n,
  input  logic [N-1:0] wire_i,
  output logic         link_ack_o,
  output logic [7:0]   data_o,
  output logic         valid_o,
  input  logic         ready_i
);
  logic [N-1:0] cap, prev, diff;
  logic hit, quiet, sure, lock, hold, busy, en;
  (* keep *) logic tok;
  always_latch if (!hold) cap = wire_i;
  assign diff = cap ^ prev;
  code_dec #(.CODE(CODE), .N(N)) u_dec (.x(diff), .d(data_o), .ok(hit));
  seu_rise_delay #(.T(T1)) u_t1 (.a(hit), .y(quiet));
  assign lock = rst_n & quiet;
  assign hold = lock | tok;
  seu_rise_delay #(.T(T2)) u_t2 (.a(lock & hit), .y(sure));
  assign valid_o = sure & ~tok;
  assign busy = |diff;                              // monotone while prev copies cap: no hazard
  assign tok  = rst_n & ((sure & ready_i) | (tok & (busy | ready_i | lock | sure)));
  assign en   = tok & busy;
  always_latch
    if (!rst_n)  prev = '0;
    else if (en) prev = cap;
  always_ff @(negedge tok or negedge rst_n)
    if (!rst_n) link_ack_o <= 1'b0;
    else        link_ack_o <= ~link_ack_o;
endmodule
