import Stripe.TripleResults

/-!
# Addition of a certified interval and a strictly rigid remainder

A slice of a positive mixing measure provides the full explicit width.
The remainder pays for density, translation or triangle defects, and
multiple occupation. The estimates below keep this extra term positive.
-/
noncomputable section
namespace Stripe
open Finset Real
variable {L : ℕ} [NeZero L] {V W : Site → ℝ} {ν e e' a b k w w' u u' : ℝ} {m : ℕ}

def ChargeWindow (V : Site → ℝ) (ν e w : ℝ) : Prop :=
  ∃ c : ℝ, ∀ {L : ℕ} [NeZero L] {f : Cell L → ℝ}, IsOccupation f →
    volume L * (e + c * (density f - ν) + w * |density f - ν|) ≤ energy V f

def FourWindow (V : Site → ℝ) (m : ℕ) (w : ℝ) : Prop :=
  ∃ c ε : ℝ, 0 < ε ∧ ∀ {L : ℕ} [NeZero L] {f : Cell L → ℝ}, IsOccupation f →
    volume L * (refEnergy V m + c * (density f - refDensity m) +
      w * |density f - refDensity m|) +
    ε * (volume L * |density f - refDensity m| + defects f + doublons f) ≤ energy V f

def ThreeWindow (V : Site → ℝ) (m : ℕ) (w : ℝ) : Prop :=
  ∃ c ε : ℝ, 0 < ε ∧ ∀ {L : ℕ} [NeZero L] {f : Cell L → ℝ}, IsOccupation f →
    volume L * (kEnergy V m + c * (density f - kDensity m) +
      w * |density f - kDensity m|) +
    ε * (volume L * |density f - kDensity m| + kLoss f m + doublons f) ≤ energy V f

def FiveWindows (V : Site → ℝ) (w u : ℝ) : Prop :=
  (∀ m : ℕ, 1 ≤ m → m ≤ 3 → FourWindow V m w) ∧
  (∀ m : ℕ, 1 ≤ m → m ≤ 2 → ThreeWindow V m u)

theorem symbol_add (hs : Summable V) (ht : Summable W) (x y : ℝ) :
    symbol (V + W) x y = symbol V x y + symbol W x y := by
  unfold symbol
  simp only [Pi.add_apply,add_mul]
  exact (gas_summable_cos hs x y).tsum_add (gas_summable_cos ht x y)

theorem energy_add (hs : Summable V) (ht : Summable W) (f : Cell L → ℝ) :
    energy (V + W) f = energy V f + energy W f := by
  rw [energy_fourier (V := V + W) (hs.add ht),energy_fourier hs,energy_fourier ht]
  simp only [symbol_add hs ht,mul_add,sum_add_distrib]

theorem refEnergy_add (hs : Summable V) (ht : Summable W) (m : ℕ) :
    refEnergy (V + W) m = refEnergy V m + refEnergy W m := by
  simp only [refEnergy,symbol_add hs ht]
  ring

theorem kEnergy_add (hs : Summable V) (ht : Summable W) (m : ℕ) :
    kEnergy (V + W) m = kEnergy V m + kEnergy W m := by
  simp only [kEnergy,symbol_add hs ht]
  ring

theorem ChargeWindow.add (h : ChargeWindow V ν e w) (h' : ChargeWindow W ν e' w')
    (hs : Summable V) (ht : Summable W) : ChargeWindow (V + W) ν (e + e') (w + w') := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := h'
  refine ⟨c+d,?_⟩
  intro L _ f hf
  rw [energy_add hs ht]
  linarith only [hc hf,hd hf]

theorem ChargeWindow.add_four (h : ChargeWindow V (refDensity m) (refEnergy V m) w)
    (hs : Summable V) (ht : Summable W) (h' : AtomicGap W (refDensity m) (refEnergy W m)) :
    FourWindow (V + W) m w := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,ε,hε,hd⟩ := h'
  refine ⟨c+d,ε,hε,?_⟩
  intro L _ f hf
  rw [energy_add hs ht,refEnergy_add hs ht]
  linarith only [hc hf,hd hf]

theorem ChargeWindow.add_three (h : ChargeWindow V (kDensity m) (kEnergy V m) w)
    (hs : Summable V) (ht : Summable W) (h' : KAtomicGap W m) :
    ThreeWindow (V + W) m w := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,ε,hε,hd⟩ := h'
  refine ⟨c+d,ε,hε,?_⟩
  intro L _ f hf
  rw [energy_add hs ht,kEnergy_add hs ht]
  linarith only [hc hf,hd hf]

theorem charge_window_four (hs : Summable V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Supports V a b) (he : 0 ≤ hubbardFourCost V a b) (m : ℕ) :
    ChargeWindow V (refDensity m) (refEnergy V m) (2 * gapDelta a b) := by
  refine ⟨gapSlope V a b m,?_⟩
  intro L _ f hf
  have hg := mul_nonneg (volume_pos L).le (mul_nonneg (gamma_nonneg hc)
    (sq_nonneg (density f - refDensity m)))
  have hh := hubbard_four_floor hs ha hb hc he hf m
  unfold plateauFloor at hh
  linarith only [hh,hg]

theorem charge_window_three (hs : Summable V) (hk : 0 ≤ k)
    (hK : KSupports V k) (hKpos : 0 ≤ symbol V Kx Ky) (m : ℕ) :
    ChargeWindow V (kDensity m) (kEnergy V m) (3 * k) := by
  refine ⟨kSlope V k m,?_⟩
  intro L _ f hf
  have hg := mul_nonneg (volume_pos L).le (mul_nonneg (kGamma_nonneg hK)
    (sq_nonneg (density f - kDensity m)))
  have hh := hubbard_three_floor hs hk hK hKpos hf m
  unfold kFloor at hh
  linarith only [hh,hg]

theorem five_windows_add (hs : Summable V) (ht : Summable W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hc : Supports V a b) (hK : KSupports V k)
    (he : 0 ≤ hubbardFourCost V a b) (hKpos : 0 ≤ symbol V Kx Ky) (hrest : AtomicFiveGaps W) :
    FiveWindows (V + W) (2 * gapDelta a b) (3 * k) :=
  ⟨fun m h1 h3 => (charge_window_four hs ha hb hc he m).add_four hs ht (hrest.1 m h1 h3),
    fun m h1 h2 => (charge_window_three hs hk hK hKpos m).add_three hs ht (hrest.2 m h1 h2)⟩

theorem FourWindow.mono (h : FourWindow V m w) (hw : w' ≤ w) : FourWindow V m w' := by
  obtain ⟨c,ε,hε,hc⟩ := h
  refine ⟨c,ε,hε,?_⟩
  intro L _ f hf
  have ht := mul_le_mul_of_nonneg_right hw (mul_nonneg (volume_pos L).le
    (abs_nonneg (density f - refDensity m)))
  linarith only [ht,hc hf]

theorem ThreeWindow.mono (h : ThreeWindow V m u) (hu : u' ≤ u) : ThreeWindow V m u' := by
  obtain ⟨c,ε,hε,hc⟩ := h
  refine ⟨c,ε,hε,?_⟩
  intro L _ f hf
  have ht := mul_le_mul_of_nonneg_right hu (mul_nonneg (volume_pos L).le
    (abs_nonneg (density f - kDensity m)))
  linarith only [ht,hc hf]

theorem FiveWindows.mono (h : FiveWindows V w u) (hw : w' ≤ w) (hu : u' ≤ u) :
    FiveWindows V w' u' :=
  ⟨fun m h1 h3 => (h.1 m h1 h3).mono hw,fun m h1 h2 => (h.2 m h1 h2).mono hu⟩

end Stripe
