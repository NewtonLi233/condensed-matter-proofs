import Stripe.KGasGap

/-!
# Fourier support of an exact three-class crystal

The two nonzero modes are (4π/3,2π/3) and its negative modulo 2π.
Their cosine transforms agree even for a kernel without point symmetry.
-/
noncomputable section
namespace Stripe
open Finset Real
variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {V : Site → ℝ} {m : ℕ}

theorem kSymbol_swap (V : Site → ℝ) : symbol V Ky Kx = symbol V Kx Ky := by
  unfold symbol
  apply tsum_congr
  intro v
  have he : phase v Ky Kx = -phase v Kx Ky + ((v.1+v.2:ℤ):ℝ) * (2*π) := by
    simp only [phase,Kx,Ky,Int.cast_add]
    ring
  rw [he,cos_add_int_mul_two_pi,cos_neg]

theorem kMode_third {u : ZMod L} (h : 3*u = 0) (hn : u ≠ 0) :
    mode u = Ky ∨ mode u = Kx := by
  have hd : L ∣ 3 * u.val := by
    rw [← CharP.cast_eq_zero_iff (ZMod L) L]
    push_cast
    rw [ZMod.natCast_zmod_val,h]
  have hu := u.val_lt
  have hn' : u.val ≠ 0 := mt (ZMod.val_eq_zero u).mp hn
  obtain ⟨t,ht⟩ := hd
  have hlt : t < 3 := Nat.lt_of_mul_lt_mul_left (a := L) (by
    rw [← ht,Nat.mul_comm L 3]; omega)
  have he : t = 1 ∨ t = 2 := by
    by_cases hz : t = 0
    · rw [hz,Nat.mul_zero] at ht
      omega
    omega
  have hd' : (3:ℝ) * (u.val:ℝ) = (L:ℝ) * (t:ℝ) := by exact_mod_cast ht
  have hp : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rcases he with rfl|rfl
  · left
    rw [mode,Ky,div_eq_iff hp]
    simp only [Nat.cast_one,Nat.cast_ofNat] at hd'
    linear_combination (2*π/3) * hd'
  · right
    rw [mode,Kx,div_eq_iff hp]
    simp only [Nat.cast_one,Nat.cast_ofNat] at hd'
    linear_combination (2*π/3) * hd'

theorem kModes_sum {k : Cell L} (hn : k ≠ 0) (h : k.1+k.2 = 0) :
    mode k.1 + mode k.2 = 2*π := by
  have hd : L ∣ k.1.val + k.2.val := by
    rw [← CharP.cast_eq_zero_iff (ZMod L) L]
    simp only [Nat.cast_add,ZMod.natCast_zmod_val,h]
  have hx := k.1.val_lt
  have hy := k.2.val_lt
  have hne : k.1.val+k.2.val ≠ 0 := by
    intro he
    exact hn (Prod.ext ((ZMod.val_eq_zero _).mp (by omega))
      ((ZMod.val_eq_zero _).mp (by omega)))
  have he := Nat.eq_of_dvd_of_lt_two_mul hne hd (by omega)
  have he' : (k.1.val:ℝ) + (k.2.val:ℝ) = (L:ℝ) := by exact_mod_cast he
  rw [mode,mode,← add_div,← mul_add,he',mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L))]

theorem kModes_support (hl : kLoss f m = 0) {k : Cell L} (hk : amplitude f k ≠ 0) :
    k.1 + k.2 = 0 ∧ 3*k.1 = 0 := by
  have h := (kLoss_zero _ _).mp hl
  have hp (p : Cell L) : f (p+(1,1)) = f p := by
    have he : ((1,0):Cell L)+(0,1) = (1,1) := by ext <;> simp
    rw [← he,← add_assoc,h.diag]
  have hq (p : Cell L) : f (p+(3,0)) = f p := by
    have he : ((1,0):Cell L)+(1,0)+(1,0) = (3,0) := by
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
    rw [← he,← add_assoc,← add_assoc,h.period]
  have hx := amplitude_period f k (1,1) hp hk
  have hy := amplitude_period f k (3,0) hq hk
  simp only [wave,one_mul,zero_mul,add_zero] at hx hy
  exact ⟨ZMod.injective_stdAddChar (hx.trans (AddChar.map_zero_eq_one _).symm),
    ZMod.injective_stdAddChar (hy.trans (AddChar.map_zero_eq_one _).symm)⟩

theorem kModes_symbol (V : Site → ℝ) (hl : kLoss f m = 0) {k : Cell L}
    (hn : k ≠ 0) (hk : amplitude f k ≠ 0) :
    symbol V (mode k.1) (mode k.2) = symbol V Kx Ky := by
  obtain ⟨hs,ht⟩ := kModes_support hl hk
  have hsum := kModes_sum hn hs
  have hne : k.1 ≠ 0 := by
    intro h
    rw [h,zero_add] at hs
    exact hn (Prod.ext h hs)
  have hπ : Ky + Kx = 2*π := by unfold Kx Ky; ring
  rcases kMode_third ht hne with h|h
  · rw [h,show mode k.2 = Kx by linarith only [hsum,hπ,h],kSymbol_swap]
  · rw [h,show mode k.2 = Ky by linarith only [hsum,hπ,h]]

theorem kEnergy_exact (hs : Summable V) (hf : IsBinary f) (hl : kLoss f m = 0) :
    energy V f = volume L * kEnergy V m := by
  have he (k : Cell L) : mass f k * symbol V (mode k.1) (mode k.2) =
      mass f k * symbol V Kx Ky +
      (if k = 0 then mass f k * (symbol V 0 0 - symbol V Kx Ky) else 0) := by
    by_cases h : k = 0
    · rw [if_pos h,h]
      simp only [mode,Prod.fst_zero,Prod.snd_zero,ZMod.val_zero,Nat.cast_zero,
        mul_zero,zero_div]
      ring
    · rw [if_neg h,add_zero]
      by_cases h' : amplitude f k = 0
      · simp [mass,h']
      · rw [kModes_symbol V hl h h']
  rw [energy_fourier hs]
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,total_mass,hf.corr_zero,
    Finset.sum_ite_eq',mem_univ,ite_true,mass_zero_mode,kLoss_density f m hl,kEnergy]
  ring

end Stripe
