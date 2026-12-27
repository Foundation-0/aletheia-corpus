// Clocked tile: operands registered on every cycle, accumulator updated on every cycle.
module sync_tile_baseline (input wire clk, input wire rst_n,
                           input wire [31:0] a, input wire [31:0] b, output reg [19:0] acc);
  reg [31:0] ar, br;
  wire [19:0] s;
  dp4_plain u_dp (.a(ar), .b(br), .acc(acc), .s(s));
  always @(posedge clk or negedge rst_n)
    if (!rst_n) begin
      ar <= 32'd0; br <= 32'd0; acc <= 20'd0;
    end else begin
      ar <= a; br <= b; acc <= s;
    end
endmodule
