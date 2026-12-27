(* keep_hierarchy *) module c2(input a,b, output q); assign q=(a&b)|(q&(a|b)); endmodule
module mac(input clk,rst_n,input [7:0] a,b,output reg [15:0] acc); reg [7:0] ar,br;
always @(posedge clk) begin ar<=a; br<=b; end
always @(posedge clk or negedge rst_n) if(!rst_n) acc<=0; else acc<=acc+ar*br; endmodule
