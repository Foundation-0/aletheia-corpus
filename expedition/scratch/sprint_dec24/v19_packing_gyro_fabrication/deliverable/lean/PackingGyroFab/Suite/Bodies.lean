import PackingGyroFab.Checker
/- Written by python/test_packing_gyro_fab.py. The kernel recomputes every verdict. -/
namespace PackingGyroFab.Suite

/-! ### Genuine certificates -/

def body_plate : BodyCert :=
  ⟨[⟨5/2, 1, 0, 0⟩, ⟨5/2, -1, 0, 0⟩, ⟨3/2, 0, 1, 0⟩, ⟨3/2, 0, -1, 0⟩], ⟨3, 5, 8⟩⟩
theorem body_plate_verdict : body_plate.faults = [] := by decide +kernel
theorem body_plate_claim : body_plate.Claim := body_plate.sound body_plate_verdict

def body_block : BodyCert :=
  ⟨[⟨3/2, 1, 0, 0⟩, ⟨3/2, -1, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨1, 0, -1, 0⟩, ⟨1/2, 0, 0, 1⟩, ⟨1/2, 0, 0, -1⟩], ⟨3, 4, 5⟩⟩
theorem body_block_verdict : body_block.faults = [] := by decide +kernel
theorem body_block_claim : body_block.Claim := body_block.sound body_block_verdict

def body_long : BodyCert :=
  ⟨[⟨77/29, 1, 0, 0⟩, ⟨77/29, -1, 0, 0⟩, ⟨68/29, 0, 1, 0⟩, ⟨68/29, 0, -1, 0⟩, ⟨48/29, 0, 0, 1⟩, ⟨48/29, 0, 0,
     -1⟩], ⟨8, 250/29, 10⟩⟩
theorem body_long_verdict : body_long.faults = [] := by decide +kernel
theorem body_long_claim : body_long.Claim := body_long.sound body_long_verdict

def energy_major : EnergyCert :=
  ⟨⟨3, 5, 8⟩, ⟨0, 0, 5⟩, 25, 25/8, .major⟩
theorem energy_major_verdict : energy_major.faults = [] := by decide +kernel
theorem energy_major_claim : energy_major.Claim := energy_major.sound energy_major_verdict

def energy_minor : EnergyCert :=
  ⟨⟨3, 5, 8⟩, ⟨5, 0, 0⟩, 25, 25/3, .minor⟩
theorem energy_minor_verdict : energy_minor.faults = [] := by decide +kernel
theorem energy_minor_claim : energy_minor.Claim := energy_minor.sound energy_minor_verdict

def energy_middle : EnergyCert :=
  ⟨⟨3, 5, 8⟩, ⟨0, 5, 0⟩, 25, 5, .between⟩
theorem energy_middle_verdict : energy_middle.faults = [] := by decide +kernel
theorem energy_middle_claim : energy_middle.Claim := energy_middle.sound energy_middle_verdict

def energy_general : EnergyCert :=
  ⟨⟨3, 4, 5⟩, ⟨2, -3, 6⟩, 49, 647/60, .between⟩
theorem energy_general_verdict : energy_general.faults = [] := by decide +kernel
theorem energy_general_claim : energy_general.Claim := energy_general.sound energy_general_verdict

def flip_plate : FlipCert :=
  ⟨⟨3, 5, 8⟩, 3, 4, 5, 1/2⟩
theorem flip_plate_verdict : flip_plate.faults = [] := by decide +kernel
theorem flip_plate_claim : flip_plate.Claim := flip_plate.sound flip_plate_verdict

def flip_long : FlipCert :=
  ⟨⟨8, 250/29, 10⟩, 4, 3, 5, 3/50⟩
theorem flip_long_verdict : flip_long.faults = [] := by decide +kernel
theorem flip_long_claim : flip_long.Claim := flip_long.sound flip_long_verdict

def spin_flip : SpinCert :=
  ⟨⟨3, 5, 8⟩, ⟨9/5, -4, 12/5⟩, [⟨40/49, 0, ⟨12/5, -3, 16/5⟩⟩, ⟨40/27, 0, ⟨3, 0, 4⟩⟩, ⟨40/27, 0, ⟨12/5, 3,
     16/5⟩⟩, ⟨40/49, 0, ⟨9/5, 4, 12/5⟩⟩], 0⟩
theorem spin_flip_verdict : spin_flip.faults = [] := by decide +kernel
theorem spin_flip_claim : spin_flip.Claim := spin_flip.sound spin_flip_verdict

def spin_leaves_minor : SpinCert :=
  ⟨⟨3, 5, 8⟩, ⟨6, 3, 2⟩, [⟨40/27, 1/6, ⟨3, 6, -2⟩⟩, ⟨8064/64153, 25/42, ⟨2, 6, -3⟩⟩, ⟨26240/20657, 9/82, ⟨2, 3,
     -6⟩⟩], 20/3⟩
theorem spin_leaves_minor_verdict : spin_leaves_minor.faults = [] := by decide +kernel
theorem spin_leaves_minor_claim : spin_leaves_minor.Claim := spin_leaves_minor.sound spin_leaves_minor_verdict

def spin_free : SpinCert :=
  ⟨⟨3, 4, 5⟩, ⟨6, -2, 3⟩, [⟨5/3, 0, ⟨6, 2, 3⟩⟩], 0⟩
theorem spin_free_verdict : spin_free.faults = [] := by decide +kernel
theorem spin_free_claim : spin_free.Claim := spin_free.sound spin_free_verdict

/-! ### Tampered certificates -/

def bad_body_negative : BodyCert :=
  ⟨[⟨5/2, 1, 0, 0⟩, ⟨5/2, -1, 0, 0⟩, ⟨3/2, 0, 1, 0⟩, ⟨3/2, 0, -1, 0⟩, ⟨-1, 0, 0, 0⟩], ⟨3, 5, 8⟩⟩
theorem bad_body_negative_verdict : bad_body_negative.faults = [.massNotPositive] := by decide +kernel

def bad_body_centre : BodyCert :=
  ⟨[⟨5/2, 1, 0, 0⟩, ⟨5/2, -1, 0, 0⟩, ⟨3/2, 0, 1, 0⟩, ⟨3/2, 0, -1, 0⟩, ⟨1, 0, 0, 1⟩], ⟨4, 6, 8⟩⟩
theorem bad_body_centre_verdict : bad_body_centre.faults = [.centreOff] := by decide +kernel

def bad_body_tilted : BodyCert :=
  ⟨[⟨5/2, 1, 0, 0⟩, ⟨5/2, -1, 0, 0⟩, ⟨3/2, 0, 1, 0⟩, ⟨3/2, 0, -1, 0⟩, ⟨1, 1, 1, 0⟩, ⟨1, -1, -1, 0⟩], ⟨5, 7, 12⟩⟩
theorem bad_body_tilted_verdict : bad_body_tilted.faults = [.axesMixed] := by decide +kernel

def bad_body_impossible : BodyCert :=
  ⟨[⟨5/2, 1, 0, 0⟩, ⟨5/2, -1, 0, 0⟩, ⟨3/2, 0, 1, 0⟩, ⟨3/2, 0, -1, 0⟩], ⟨1, 2, 4⟩⟩
theorem bad_body_impossible_verdict : bad_body_impossible.faults = [.momentMismatch] := by decide +kernel

def bad_body_order : BodyCert :=
  ⟨[⟨5/2, 0, 1, 0⟩, ⟨5/2, 0, -1, 0⟩, ⟨3/2, 1, 0, 0⟩, ⟨3/2, -1, 0, 0⟩], ⟨5, 3, 8⟩⟩
theorem bad_body_order_verdict : bad_body_order.faults = [.momentsNotOrdered] := by decide +kernel

def bad_energy_top : EnergyCert :=
  ⟨⟨5, 5, 8⟩, ⟨0, 5, 0⟩, 25, 5, .minor⟩
theorem bad_energy_top_verdict : bad_energy_top.faults = [.momentsNotOrdered] := by decide +kernel

def bad_energy_momentum : EnergyCert :=
  ⟨⟨3, 5, 8⟩, ⟨0, 5, 0⟩, 24, 5, .between⟩
theorem bad_energy_momentum_verdict : bad_energy_momentum.faults = [.momentumMismatch] := by decide +kernel

def bad_energy_value : EnergyCert :=
  ⟨⟨3, 5, 8⟩, ⟨0, 5, 0⟩, 25, 6, .between⟩
theorem bad_energy_value_verdict : bad_energy_value.faults = [.energyMismatch] := by decide +kernel

def bad_energy_place : EnergyCert :=
  ⟨⟨3, 5, 8⟩, ⟨0, 5, 0⟩, 25, 5, .major⟩
theorem bad_energy_place_verdict : bad_energy_place.faults = [.placeMismatch] := by decide +kernel

def bad_flip_negative_moments : FlipCert :=
  ⟨⟨-6, -10/3, -8/3⟩, 3, 4, 5, 1/2⟩
theorem bad_flip_negative_moments_verdict : bad_flip_negative_moments.faults = [.momentsNotOrdered] := by decide +kernel

def bad_flip_negative_amplitude : FlipCert :=
  ⟨⟨3, 5, 8⟩, -3, -4, 5, 1/2⟩
theorem bad_flip_negative_amplitude_verdict : bad_flip_negative_amplitude.faults = [.amplitudeNotPositive] := by decide +kernel

def bad_flip_third_moment : FlipCert :=
  ⟨⟨3, 5, 9⟩, 3, 4, 5, 1/2⟩
theorem bad_flip_third_moment_verdict : bad_flip_third_moment.faults = [.firstFails, .secondFails] := by decide +kernel

def bad_flip_second_moment : FlipCert :=
  ⟨⟨3, 4, 8⟩, 3, 4, 5, 1/2⟩
theorem bad_flip_second_moment_verdict : bad_flip_second_moment.faults = [.firstFails, .thirdFails] := by decide +kernel

def bad_flip_first_moment : FlipCert :=
  ⟨⟨2, 5, 8⟩, 3, 4, 5, 1/2⟩
theorem bad_flip_first_moment_verdict : bad_flip_first_moment.faults = [.secondFails, .thirdFails] := by decide +kernel

def bad_flip_rate : FlipCert :=
  ⟨⟨3, 5, 8⟩, 3, 4, 5, 1⟩
theorem bad_flip_rate_verdict : bad_flip_rate.faults = [.firstFails, .secondFails, .thirdFails] := by decide +kernel

def bad_spin_top : SpinCert :=
  ⟨⟨3, 3, 5⟩, ⟨6, -2, 3⟩, [⟨5/3, 0, ⟨6, 2, 3⟩⟩], 0⟩
theorem bad_spin_top_verdict : bad_spin_top.faults = [.momentsNotOrdered] := by decide +kernel

def bad_spin_backwards : SpinCert :=
  ⟨⟨3, 4, 5⟩, ⟨6, 2, 3⟩, [⟨-5/3, 0, ⟨6, -2, 3⟩⟩], 0⟩
theorem bad_spin_backwards_verdict : bad_spin_backwards.faults = [.timeNotPositive] := by decide +kernel

def bad_spin_gains : SpinCert :=
  ⟨⟨3, 5, 8⟩, ⟨-3, 6, -2⟩, [⟨40/27, -1/6, ⟨-6, 3, 2⟩⟩], -18/5⟩
theorem bad_spin_gains_verdict : bad_spin_gains.faults = [.frictionNegative] := by decide +kernel

def bad_spin_time : SpinCert :=
  ⟨⟨3, 5, 8⟩, ⟨6, 3, 2⟩, [⟨1, 1/6, ⟨3, 6, -2⟩⟩, ⟨8064/64153, 25/42, ⟨2, 6, -3⟩⟩, ⟨26240/20657, 9/82, ⟨2, 3,
     -6⟩⟩], 20/3⟩
theorem bad_spin_time_verdict : bad_spin_time.faults = [.stepFails] := by decide +kernel

def bad_spin_free_of_charge : SpinCert :=
  ⟨⟨3, 5, 8⟩, ⟨6, 3, 2⟩, [⟨40/27, 1/6, ⟨3, 6, -2⟩⟩, ⟨8064/64153, 25/42, ⟨2, 6, -3⟩⟩, ⟨26240/20657, 9/82, ⟨2, 3,
     -6⟩⟩], 0⟩
theorem bad_spin_free_of_charge_verdict : bad_spin_free_of_charge.faults = [.lossMismatch] := by decide +kernel

end PackingGyroFab.Suite
