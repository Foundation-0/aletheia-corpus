import Std

/- Finite calculation in the uniform-field reversal.
   q = tan(angle)^2. Real part of the product of five factors
   (1 + i*spin*tan(angle)) has coefficients 1, -sumPairs, sumFours.
   The identities use that a product of four spins is the product of
   all five times the remaining spin. Analytic steps are on paper. -/
namespace Five

def spins : List (List Int) :=
  [(-1 : Int),1].flatMap fun a => [-1,1].flatMap fun b =>
  [-1,1].flatMap fun c => [-1,1].flatMap fun d =>
  [-1,1].map fun e => [a,b,c,d,e]

def weight : List Int → Int
 | [a,b,c,d,e] => 150 + 147*a*b + 10*(a+b)*(c+d+e) + 2*(c*d+c*e+d*e)
 | _ => 0

def pairs : List Int → Int
 | [] => 0
 | a::s => a*s.sum + pairs s

def restricted : List Int → Bool
 | a::b::_ => a != b
 | _ => false

def coeff (f : List Int → Int) (domain : List (List Int)) :=
  (domain.map (fun s => weight s * f s)).sum

def triple (d : List (List Int)) :=
  (coeff (fun _ => 1) d, coeff (fun s => -pairs s) d,
   coeff (fun s => (s.foldl (· * ·) 1)*s.sum) d)

theorem positive : spins.length = 32 ∧
    spins.all (fun s => decide (weight s ≥ 1)) = true := by decide
set_option maxRecDepth 8192 in
theorem full : triple spins = ((4800 : Int), -6816, 0) := by decide
set_option maxRecDepth 8192 in
theorem opposite : triple (spins.filter restricted) = ((48 : Int), -48, -96) := by decide
theorem test : (4800 : Int)*71 = 6816*50 ∧
    (48 : Int)*71^2 - 48*50*71 - 96*50^2 = -168432 := by decide
#print axioms positive
#print axioms full
#print axioms opposite
#print axioms test
end Five
