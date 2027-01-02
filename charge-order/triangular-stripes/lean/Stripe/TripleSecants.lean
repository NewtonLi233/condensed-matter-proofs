import Stripe.TripleUniform

/-!
# Elimination and recovery of the supporting slope

A test on either side of the target produces a secant. Multiplying
by the opposite signed displacement eliminates the unknown slope.
For a fixed positive penalty, the remaining inequalities are linear
in the kernel and suffice to recover a single slope for every test.
-/
noncomputable section
namespace Stripe

namespace Secants
variable {X : Type*} {d P G : X → ℝ} {w c : ℝ}

def Pair (d : X → ℝ) := {z : X × X // 0 ≤ d z.1 ∧ d z.2 ≤ 0}

def balance (d G : X → ℝ) (z : Pair d) : ℝ :=
  G z.val.1 * (-d z.val.2) + G z.val.2 * d z.val.1

theorem balance_nonneg (h : ∀ x, 0 ≤ P x) (z : Pair d) : 0 ≤ balance d P z :=
  add_nonneg (mul_nonneg (h _) (neg_nonneg.mpr z.property.2))
    (mul_nonneg (h _) z.property.1)

theorem eliminate (h : ∀ x, c * d x + w * P x ≤ G x) (z : Pair d) :
    w * balance d P z ≤ balance d G z := by
  have hx := mul_le_mul_of_nonneg_right (h z.val.1) (neg_nonneg.mpr z.property.2)
  have hy := mul_le_mul_of_nonneg_right (h z.val.2) z.property.1
  unfold balance
  linarith only [hx,hy]

theorem recover (hl : ∃ x, d x < 0) (hr : ∃ x, 0 < d x)
    (h : ∀ z : Pair d, w * balance d P z ≤ balance d G z) :
    ∃ c : ℝ, ∀ x, c * d x + w * P x ≤ G x := by
  let A := fun x => G x - w * P x
  let S : Set ℝ := {r | ∃ y, d y < 0 ∧ r = A y / d y}
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  have hs : S.Nonempty := ⟨_,l,hl,rfl⟩
  have hh (x y : X) (hx : 0 ≤ d x) (hy : d y ≤ 0) :
      A x * d y ≤ A y * d x := by
    have hz := h ⟨(x,y),hx,hy⟩
    change w * (P x * (-d y) + P y * d x) ≤ G x * (-d y) + G y * d x at hz
    unfold A
    linarith only [hz]
  have hu (x : X) (hx : 0 < d x) : ∀ t ∈ S, t ≤ A x / d x := by
    rintro _ ⟨y,hy,rfl⟩
    rw [div_le_iff_of_neg hy,div_mul_eq_mul_div,div_le_iff₀ hx]
    exact hh x y hx.le hy.le
  have hb : BddAbove S := ⟨_,hu r hr⟩
  refine ⟨sSup S,?_⟩
  intro x
  rw [← le_sub_iff_add_le]
  change sSup S * d x ≤ A x
  rcases lt_trichotomy (d x) 0 with hx|hx|hx
  · exact (div_le_iff_of_neg hx).mp (le_csSup hb ⟨x,hx,rfl⟩)
  · have he := hh x l hx.ge hl.le
    rw [hx,mul_zero] at he
    rw [hx,mul_zero]
    exact nonneg_of_mul_nonpos_left he hl
  · exact (le_div_iff₀ hx).mp (csSup_le hs (hu x hx))

end Secants

open MeasureTheory Secants
variable {V : Site → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ}

theorem Widths.uniform_slope (r : Widths V μ W) {X : Type*} (d P G : X → ℝ)
    (F : X → ℝ → ℝ) (hl : ∃ x, d x < 0) (hr : ∃ x, 0 < d x)
    (hp : ∀ x, 0 ≤ P x)
    (hi : ∀ x, Integrable (fun t => W t * F x t) μ ∧
      (∫ t, W t * F x t ∂μ) = G x)
    (hh : ∀ t, 0 < t → ∃ c w : ℝ, 0 < w ∧ ∀ x, c * d x + w * P x ≤ F x t) :
    ∃ c w : ℝ, 0 < w ∧ ∀ x, c * d x + w * P x ≤ G x := by
  let H := fun (z : Pair d) (t : ℝ) => balance d (fun x => F x t) z
  have he (z : Pair d) : Integrable (fun t => W t * H z t) μ ∧
      (∫ t, W t * H z t ∂μ) = balance d G z := by
    have hx := (hi z.val.1).1.mul_const (-d z.val.2)
    have hy := (hi z.val.2).1.mul_const (d z.val.1)
    have hH : (fun t => W t * H z t) =
        fun t => W t * F z.val.1 t * (-d z.val.2) + W t * F z.val.2 t * d z.val.1 := by
      funext t
      unfold H balance
      ring
    rw [hH]
    refine ⟨hx.add hy,?_⟩
    rw [integral_add hx hy,integral_mul_const,integral_mul_const,(hi _).2,(hi _).2]
    rfl
  have ht (t : ℝ) (ht : 0 < t) : ∃ w : ℝ, 0 < w ∧ ∀ z, w * balance d P z ≤ H z t := by
    obtain ⟨c,w,hw,h⟩ := hh t ht
    exact ⟨w,hw,eliminate (G := fun x => F x t) h⟩
  obtain ⟨w,hw,h⟩ := r.uniform_family (balance d P) H (balance_nonneg hp)
    (fun z => (he z).1) ht
  obtain ⟨c,hc⟩ := recover hl hr (fun z => (h z).trans_eq (he z).2)
  exact ⟨c,w,hw,hc⟩

end Stripe
