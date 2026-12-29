import QldpcKunneth
open QldpcKunneth
/-- A number together with a proof that it equals `n`. The number is read off the theorem. -/
structure Cert (n : Nat) where
  v : Nat
  h : n = v
structure DimCert {ι : Type} (S : (ι → Bool) → Prop) where
  v : Nat
  h : HasDim S v

#eval IO.FS.writeFile "../work/params.txt" <| String.join <|
  [("p127 n", (⟨_, rect_dimension.1⟩ : Cert _).v),
   ("p127 k", (⟨_, rect_dimension.2.1⟩ : Cert _).v),
   ("p127 rank_X", (⟨_, rank_rectX⟩ : Cert _).v),
   ("p127 rank_Z", (⟨_, rank_rectZ⟩ : Cert _).v),
   ("w6 n", (⟨_, (product_qubits false).1⟩ : Cert _).v),
   ("w6 k", (⟨_, product_six⟩ : Cert _).v),
   ("w6 rank_X", (⟨_, (product_ranks false).1⟩ : Cert _).v),
   ("w6 rank_Z", (⟨_, (product_ranks false).2⟩ : Cert _).v),
   ("w6 K", (⟨_, factor_kernel false⟩ : DimCert _).v),
   ("w8 n", (⟨_, (product_qubits true).1⟩ : Cert _).v),
   ("w8 k", (⟨_, product_eight⟩ : Cert _).v),
   ("w8 rank_X", (⟨_, (product_ranks true).1⟩ : Cert _).v),
   ("w8 rank_Z", (⟨_, (product_ranks true).2⟩ : Cert _).v),
   ("w8 K", (⟨_, factor_kernel true⟩ : DimCert _).v),
   ("l6 k", (⟨_, lifted_factor false⟩ : Cert _).v),
   ("l6 rank_X", (⟨_, (lifted_factor_ranks false).1⟩ : Cert _).v),
   ("l6 rank_Z", (⟨_, (lifted_factor_ranks false).2⟩ : Cert _).v),
   ("l8 k", (⟨_, lifted_factor true⟩ : Cert _).v),
   ("l8 rank_X", (⟨_, (lifted_factor_ranks true).1⟩ : Cert _).v),
   ("l8 rank_Z", (⟨_, (lifted_factor_ranks true).2⟩ : Cert _).v),
   ("gb127 k", (⟨_, bicycle_127⟩ : Cert _).v),
   ("gb127 rank_X", (⟨_, bicycle_127_ranks.1⟩ : Cert _).v),
   ("gb127 rank_Z", (⟨_, bicycle_127_ranks.2⟩ : Cert _).v),
   ("gb63 k", (⟨_, bicycle_63⟩ : Cert _).v),
   ("gb63 rank_X", (⟨_, bicycle_63_ranks.1⟩ : Cert _).v),
   ("gb63 rank_Z", (⟨_, bicycle_63_ranks.2⟩ : Cert _).v),
   ("gb12 k", (⟨_, bicycle_even.2⟩ : Cert _).v),
   ("gb12 rank_X", (⟨_, bicycle_12_ranks.1⟩ : Cert _).v),
   ("gb12 rank_Z", (⟨_, bicycle_12_ranks.2⟩ : Cert _).v),
   ("gb7 Ka", (⟨_, equal_kernels_zero_logical.1⟩ : DimCert _).v),
   ("gb7 Kb", (⟨_, equal_kernels_zero_logical.2.1⟩ : DimCert _).v),
   ("gb7 k", (⟨_, equal_kernels_zero_logical.2.2⟩ : Cert _).v),
   ("d3 K", (⟨_, diagonal_eight_logical.1⟩ : DimCert _).v),
   ("d3 k", (⟨_, diagonal_eight_logical.2⟩ : Cert _).v)].map
  fun p => s!"{p.1} {p.2}\n"
