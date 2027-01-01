import FullRange.Plateau
import FullRange.Defect
import FullRange.SmallSupport
import FullRange.Small
import FullRange.Polynomials

namespace FullRange

variable {q : ℕ} [NeZero q]

/-- The abstract theorem for a split kernel. The analytic identification
of the screened potential with this model is given in the accompanying paper. -/
theorem fullrange_certificate (D : Model q) :
    (∀ r : ZMod 3, Binary (crystal (q:=q) r) ∧
      count (crystal (q:=q) r) = mass0 q ∧ energy D (crystal r) = optimum D) ∧
    Function.Injective (crystal (q:=q)) ∧
    (∀ f : Torus q → ℝ, Binary f → count f = mass0 q →
      optimum D + D.hi.kappa * nn f (1,0) (0,1) ≤ energy D f ∧
      (energy D f = optimum D ↔ ∃ r, f = crystal r)) ∧
    (∀ μ : ℝ, lowerMu D ≤ μ → μ ≤ upperMu D → ∀ (r : ZMod 3) (f : Torus q → ℝ),
      Binary f → energy D (crystal r) - μ * mass0 q ≤ energy D f - μ * count f) ∧
    (0 < upperMu D - lowerMu D ∧ upperMu D - lowerMu D = 3*D.hi.kappa) ∧
    (∀ a b : Torus q → ℝ, Binary a → Binary b →
      count a = mass0 q + 1 → count b = mass0 q - 1 →
      3*D.hi.kappa ≤ energy D a + energy D b - 2 * optimum D) := by
  refine ⟨fun r => ⟨crystal_binary r,crystal_mass r,crystal_energy D r⟩,
    crystal_injective,?_,?_,plateau_width D,fun _ _ ha hb hx hy => charge_gap D ha hb hx hy⟩
  · intro f hf hm
    have h := energy_floor D hf
    rw [hm, sub_self,mul_zero,add_zero] at h
    exact ⟨h,(canonical_minimum D hf hm).2⟩
  · intro μ h1 h2 r f hf
    simpa only [crystal_mass] using grand_plateau D h1 h2 r hf

/-- A positive increment of the interaction with the same crystalline
minimizers gives a strictly larger addition-removal energy bound. -/
theorem gap_increment (D : Model q) (V : (Torus q → ℝ) → ℝ)
    (a b p m : Torus q → ℝ) (ha : Binary a) (hb : Binary b)
    (hx : count a = mass0 q + 1) (hy : count b = mass0 q - 1)
    (hp : V p ≤ V a) (hm : V m ≤ V b) (r : ZMod 3) :
    V p + V m - 2 * V (crystal r) + 3*D.hi.kappa ≤
    (V a + energy D a) + (V b + energy D b) -
      2 * (V (crystal r) + energy D (crystal r)) := by
  rw [crystal_energy]
  linarith only [hp,hm,charge_gap D ha hb hx hy]

/-- The two linear certificates used in the Gaussian integral. Sectors
beyond the second layer are bounded by ordinary geometric series in the text. -/
theorem shell_polynomial_comparison {x S T X : ℝ}
    (ht : T ≤ x^3+2*x^9+2*x^12+10*x^21)
    (hs : x^3+x^9+x^12 ≤ S)
    (hr : X ≤ 2*x^7+5*x^12) :
    let K := x-5*T+4*x^4
    let M := 3*(x+x^4+X)-6*S
    x*gpoly x ≤ K ∧ x*hpoly x ≤ 4*K-(M-x) := by
  dsimp only [gpoly,hpoly]
  constructor <;> linarith only [ht,hs,hr]

/-- For the small triangle comparison a separate upper bound on S and
a lower bound on X are needed. -/
theorem cluster_polynomial_comparison {x S X : ℝ}
    (hs : S ≤ x^3+x^9+x^12+4*x^21) (hr : 2*x^7 ≤ X) :
    let M := 3*(x+x^4+X)-6*S
    x*dpoly x ≤ 2*M-5*x+6*x^3-3*x^4 := by
  dsimp only [dpoly]
  linarith only [hs,hr]

/-- Incidences of the selected interstitial triangles with the holes.
z counts selected triangles containing no holes, t counts full triangles.
r is the incidence count and e the number sharing an edge. -/
theorem incidence_bound (m r e a z h t p : ℕ)
    (ha : a + r = 3*m+e) (hk : r+z+t = m+p) (hb : p ≤ h+e) :
    2*m+z+t ≤ a+h := by omega

end FullRange
