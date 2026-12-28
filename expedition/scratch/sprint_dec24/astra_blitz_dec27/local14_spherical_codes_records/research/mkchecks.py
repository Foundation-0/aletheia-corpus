with open('checks','w') as f:
 for i in range(60):
  print(f'theorem row{i} : reps.all (good v{i}) = true := by decide +kernel',file=f)
 print('theorem full : reps.all (fun x => reps.all (good x)) = true := by',file=f)
 print('  exact '+'(Bool.and_eq_true_iff.mpr ⟨row0,',file=f)
 for i in range(1,60):print('    Bool.and_eq_true_iff.mpr ⟨row'+str(i)+',',file=f)
 print('    rfl'+'⟩'*60+')',file=f)
