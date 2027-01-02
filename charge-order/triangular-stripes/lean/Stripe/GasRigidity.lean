import Stripe.GasEnergy

/-!
# Equality in the energy estimate

The only possible Fourier modes of a function fixed by both double steps
have phases zero or π in each component. All three nonzero modes attain
the same interaction value. At quarter, half and three-quarter filling the
nearest-neighbour correction in the lower bound cancels.
-/
noncomputable section
namespace Stripe
open Finset Real

variable {L : ℕ} [NeZero L] {f : Cell L → ℝ} {V : Site → ℝ} {a b : ℝ}

theorem amplitude_period (f : Cell L → ℝ) (k v : Cell L)
    (hp : ∀ p, f (p+v) = f p) (hk : amplitude f k ≠ 0) : wave k v = 1 := by
  have he : amplitude f k * wave k v = amplitude f k := by
    rw [amplitude,Finset.sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight v)
    intro p
    change _ = (f (p+v):ℂ) * wave k (p+v)
    rw [hp,wave_add,mul_assoc]
  exact mul_left_cancel₀ hk (he.trans (mul_one _).symm)

theorem double_mode {m : ZMod L} (h : 2*m = 0) (hn : m ≠ 0) : mode m = π := by
  have hd : L ∣ 2 * m.val := by
    rw [← CharP.cast_eq_zero_iff (ZMod L) L]
    push_cast
    rw [ZMod.natCast_zmod_val,h]
  have hp := m.val_lt
  have hm : m.val ≠ 0 := mt (ZMod.val_eq_zero m).mp hn
  have he : 2 * m.val = L := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
  have he' : (2 : ℝ) * m.val = (L:ℝ) := by exact_mod_cast he
  rw [mode,div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne L))]
  calc
    _ = π * (2 * (m.val:ℝ)) := by ring
    _ = _ := by rw [he']

theorem periodTwo_support (hp : periodTwo f) {k : Cell L} (hk : amplitude f k ≠ 0) :
    2*k.1 = 0 ∧ 2*k.2 = 0 := by
  have hx := amplitude_period f k (2,0) hp.1 hk
  have hy := amplitude_period f k (0,2) hp.2 hk
  simp only [wave, zero_mul, add_zero, zero_add] at hx hy
  exact ⟨ZMod.injective_stdAddChar (hx.trans (AddChar.map_zero_eq_one _).symm),
    ZMod.injective_stdAddChar (hy.trans (AddChar.map_zero_eq_one _).symm)⟩

theorem periodTwo_symbol (hp : periodTwo f) (hm : equalM V) {k : Cell L} (hn : k ≠ 0)
    (hk : amplitude f k ≠ 0) : symbol V (mode k.1) (mode k.2) = symbol V π 0 := by
  obtain ⟨hx,hy⟩ := periodTwo_support hp hk
  have hz : mode (0 : ZMod L) = 0 := by simp [mode]
  by_cases ex : k.1 = 0
  · have ey : k.2 ≠ 0 := fun e => hn (Prod.ext ex e)
    rw [ex,hz,double_mode hy ey]
    exact hm.1
  · rw [double_mode hx ex]
    by_cases ey : k.2 = 0
    · rw [ey,hz]
    · rw [double_mode hy ey]
      exact hm.2

/-- The energy of any binary period-two configuration. -/
theorem energy_periodTwo (hs : Summable V) (hm : equalM V)
    (hf : IsBinary f) (hp : periodTwo f) :
    energy V f = volume L * (symbol V 0 0 * density f ^2 +
      symbol V π 0 * density f * (1-density f)) := by
  have he (k : Cell L) : mass f k * symbol V (mode k.1) (mode k.2) =
      mass f k * symbol V π 0 +
      (if k = 0 then mass f k * (symbol V 0 0 - symbol V π 0) else 0) := by
    by_cases h : k = 0
    · rw [if_pos h,h]
      simp only [mode,Prod.fst_zero,Prod.snd_zero,ZMod.val_zero,Nat.cast_zero,
        mul_zero,zero_div]
      ring
    · rw [if_neg h,add_zero]
      by_cases h' : amplitude f k = 0
      · simp [mass,h']
      · rw [periodTwo_symbol hp hm h h']
  rw [energy_fourier hs]
  simp only [he,Finset.sum_add_distrib, ← Finset.sum_mul,
    total_mass,hf.corr_zero,Finset.sum_ite_eq',mem_univ,ite_true,mass_zero_mode]
  ring

def commensurate (ν : ℝ) : Prop := ν = 1/4 ∨ ν = 1/2 ∨ ν = 3/4

theorem gasFloor_commensurate (V : Site → ℝ) (a : ℝ) {ν : ℝ} (hd : commensurate ν) :
    gasFloor V a ν = symbol V 0 0 * ν^2 + symbol V π 0 * ν * (1-ν) := by
  have hc : 2 * nnFloor ν - 6*ν^2 + 2*ν*(1-ν) = 0 := by
    rcases hd with rfl|rfl|rfl <;> norm_num [nnFloor,max_def]
  rw [gasFloor,hc,mul_zero,add_zero]

theorem energy_at_floor (hs : Summable V) (hm : equalM V)
    (hf : IsBinary f) (hp : periodTwo f) (hd : commensurate (density f)) (a : ℝ) :
    energy V f = volume L * gasFloor V a (density f) := by
  rw [gasFloor_commensurate _ _ hd]
  exact energy_periodTwo hs hm hf hp

theorem gas_eq_iff_periodTwo (hs : Summable V) (ha : 0 ≤ a) (hb : 0 < b)
    (hc : Supports V a b) (hm : equalM V)
    (hf : IsBinary f) (hd : commensurate (density f)) :
    energy V f = volume L * gasFloor V a (density f) ↔ periodTwo f :=
  ⟨gas_lower_rigidity hs ha hb hc hf,fun hp => energy_at_floor hs hm hf hp hd _⟩

theorem energy_excess (hs : Summable V) (ha : 0 ≤ a) (hc : Supports V a b)
    (hm : equalM V) (hf : IsBinary f) (hd : commensurate (density f))
    {g : Cell L → ℝ} (hg : IsBinary g) (hp : periodTwo g) (he : density g = density f) :
    energy V g + b/2 * defects f ≤ energy V f := by
  rw [energy_at_floor hs hm hg hp (he.symm ▸ hd) a,he]
  exact gas_bound hs ha hc hf

end Stripe
