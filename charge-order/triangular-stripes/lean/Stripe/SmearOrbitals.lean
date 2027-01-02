import Stripe.SmearImages

/-!
# Direct interaction of two independent Gaussian charges

The physical double integral is over the two individual two-dimensional
charge coordinates. Their relative displacement is Gaussian with density
parameter equal to the sum of the two parameters.
-/
noncomputable section
namespace Stripe
open MeasureTheory Real Set Filter
namespace Smear

theorem bare_measurable (d ξ : ℝ) : Measurable (bare d ξ) := by
  let f := fun p : (ℝ × ℝ) × ℝ => offsetWeight d ξ p.2 * exp (-p.2 * normSq p.1)
  have hm : Measurable f := by
    unfold f normSq
    apply ((offsetWeight_measurable_all d ξ).comp measurable_snd).mul
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := MeasureTheory.volume.restrict (Ioi 0))).measurable

theorem relativeDensity_pos {g : ℝ} (hg : 0 < g) (z : ℝ × ℝ) :
    0 < relativeDensity g z := mul_pos (by positivity) (exp_pos _)

theorem relativeDensity_even (g : ℝ) (x y : ℝ × ℝ) :
    relativeDensity g (x-y) = relativeDensity g (y-x) := by
  rw [← neg_sub y x]
  simp only [relativeDensity,normSq,Prod.fst_neg,Prod.snd_neg,neg_sq]

theorem density_product_integrable {g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (z : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ => relativeDensity g₁ y * relativeDensity g₂ (z-y)) := by
  by_contra hn
  have hz := integral_undef hn
  rw [density_convolution hg₁ hg₂] at hz
  exact (relativeDensity_pos (add_pos hg₁ hg₂) z).ne' hz

theorem two_density_average {g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    {F : ℝ × ℝ → ℝ} (hm : Measurable F)
    (hi : Integrable (fun z : ℝ × ℝ => relativeDensity (g₁+g₂) z * F z)) :
    (∫ z : ℝ × ℝ, relativeDensity (g₁+g₂) z * F z) =
      ∫ y : ℝ × ℝ, ∫ u : ℝ × ℝ, relativeDensity g₁ y * relativeDensity g₂ u * F (y-u) := by
  let f := fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    relativeDensity g₁ p.2 * relativeDensity g₂ (p.1 - p.2) * F p.1
  have hfm : Measurable f := by
    unfold f relativeDensity normSq
    simp only [Prod.fst_sub,Prod.snd_sub]
    fun_prop
  have hz (z : ℝ × ℝ) :
      (∫ y : ℝ × ℝ, f (z,y)) = relativeDensity (g₁+g₂) z * F z := by
    simp only [f]
    rw [integral_mul_const,density_convolution hg₁ hg₂]
  have hf : Integrable f (MeasureTheory.volume.prod MeasureTheory.volume) := by
    refine (integrable_prod_iff hfm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact Eventually.of_forall fun z => (density_product_integrable hg₁ hg₂ z).mul_const (F z)
    · apply hi.norm.congr
      apply Eventually.of_forall
      intro z
      change ‖relativeDensity (g₁+g₂) z * F z‖ = ∫ y, ‖f (z,y)‖
      rw [norm_mul,Real.norm_of_nonneg (relativeDensity_pos (add_pos hg₁ hg₂) z).le,
        ← density_convolution hg₁ hg₂,←integral_mul_const]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      simp only [f,norm_mul,Real.norm_of_nonneg (relativeDensity_pos hg₁ y).le,
        Real.norm_of_nonneg (relativeDensity_pos hg₂ (z-y)).le]
  have he := (integral_prod _ hf).symm.trans (integral_prod_symm _ hf)
  simp_rw [hz] at he
  rw [he]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  let G := fun u => relativeDensity g₁ y * relativeDensity g₂ u * F (y-u)
  change (∫ z, f (z,y)) = ∫ u, G u
  rw [←integral_sub_left_eq_self G MeasureTheory.volume y]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  simp only [G,f,sub_sub_cancel,relativeDensity_even g₂ y z]

end Smear
open Smear

theorem smearedGate_orbitals {d ξ g₁ g₂ : ℝ} (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (w : Site) :
    smearedGate d ξ (g₁+g₂) w =
      ∫ y : ℝ × ℝ, ∫ u : ℝ × ℝ, relativeDensity g₁ y * relativeDensity g₂ u *
        bare d ξ (cartesian w + u - y) := by
  rw [smearedGate_projection hd h0 h1 (add_pos hg₁ hg₂) w]
  have h := two_density_average hg₁ hg₂
    (F := fun z => bare d ξ (cartesian w - z))
    ((bare_measurable d ξ).comp (measurable_const.sub measurable_id))
    (smearedGate_projection_integrable hd h0 h1 (add_pos hg₁ hg₂) w)
  simpa only [sub_sub_eq_add_sub] using h

theorem smearedGate_orbital_images {d ξ g₁ g₂ : ℝ} (hd : 0 < d) (h0 : 0 < ξ) (h1 : ξ < 1)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (w : Site) :
    smearedGate d ξ (g₁+g₂) w =
      ∫ y : ℝ × ℝ, ∫ u : ℝ × ℝ, relativeDensity g₁ y * relativeDensity g₂ u *
        ∑' n, imagePair d ξ (cartesian w + u - y) n := by
  rw [smearedGate_orbitals hd h0 h1 hg₁ hg₂]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have he : ∀ᵐ u : ℝ × ℝ, u ≠ y - cartesian w := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_eq_eq_singleton] using
      (measure_singleton (μ := MeasureTheory.volume) (y - cartesian w))
  apply integral_congr_ae
  filter_upwards [he] with u hu
  have hne : cartesian w + u - y ≠ 0 := by
    intro hz
    exact hu (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_zero.mp hz)))
  rw [(bare_images hd h0 h1 hne).2]

end Stripe
