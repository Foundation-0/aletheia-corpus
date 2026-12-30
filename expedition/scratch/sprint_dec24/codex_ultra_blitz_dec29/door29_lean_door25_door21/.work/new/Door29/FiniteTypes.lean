import Door29.DenData

/-! # Exceptional Cartan matrices, positive roots and twice the Weyl vectors -/
namespace Door21.Torus

def A6 : Fin 6 → V 6 := Frame.rows 6 Roots.cartanE6
def P6 : List (V 6) := (Roots.positiveE6.map (List.map Int.toNat)).map (parse 6)
def rho6 : V 6 := peak P6

def A7 : Fin 7 → V 7 := Frame.rows 7 Roots.cartanE7
def P7 : List (V 7) := (Roots.positiveE7.map (List.map Int.toNat)).map (parse 7)
def rho7 : V 7 := peak P7

def A8 : Fin 8 → V 8 := Frame.rows 8 Roots.cartanE8
def P8 : List (V 8) := (Roots.positiveE8.map (List.map Int.toNat)).map (parse 8)
def rho8 : V 8 := peak P8

end Door21.Torus
