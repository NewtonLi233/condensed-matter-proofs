import Stripe.PoissonLine

/-!
# The triangular reciprocal lattice split into two rectangular cosets

The map (m,n) ↦ (m+n,m−n) hits precisely the integer pairs of equal parity.
A sum of two phase-shifted rectangular series isolates this image.
-/
noncomputable section
namespace Stripe.Poisson
open Real

def radius (t : ℝ) (w : Site) : ℝ :=
  exp (-(3*t/4)*(w.1:ℝ)^2) * exp (-(t/4)*(w.2:ℝ)^2)
def grid (t u v : ℝ) (w : Site) : ℝ := radius t w * cos (phase w u v)

def reflect : Equiv.Perm Site where
  toFun w := (w.1,-w.2)
  invFun w := (w.1,-w.2)
  left_inv _ := by simp
  right_inv _ := by simp

def change (z : Site) : Site := (z.1+z.2,z.1-z.2)

theorem change_injective : Function.Injective change := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [change,Prod.mk.injEq] at h ⊢
  omega

theorem grid_sum {t : ℝ} (ht : 0 < t) (u v : ℝ) : Summable (grid t u v) := by
  have hr : Summable (radius t) :=
    (zexp_summable (show 0 < 3*t/4 by positivity)).mul_of_nonneg
      (zexp_summable (show 0 < t/4 by positivity))
      (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  exact weighted_summable hr (fun w => phase w u v)

theorem grid_tsum {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    (∑' w, grid t u v w) = waves (3*t) u * waves t v := by
  let A := wave (3*t) u
  let B := wave t v
  have ha : Summable (fun n => ‖A n‖) :=
    (wave_sum (show 0 < 3*t by positivity) u).abs
  have hb : Summable (fun n => ‖B n‖) := (wave_sum ht v).abs
  have h := grid_sum ht u v
  have hf : Summable (fun w => grid t u v (reflect w)) := h.comp_injective reflect.injective
  have he (w : Site) :
      grid t u v w + grid t u v (reflect w) = 2 * (A w.1 * B w.2) := by
    simp only [grid,radius,phase,reflect,Equiv.coe_fn_mk,Int.cast_neg, neg_sq, neg_mul,
      cos_add,cos_neg,sin_neg,A,B,wave]
    ring
  have h1 := h.tsum_add hf
  rw [reflect.tsum_eq,← two_mul] at h1
  simp_rw [he,tsum_mul_left] at h1
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  change 2 * _ = 2 * ((∑' n, A n) * ∑' n, B n)
  rw [← h1,tsum_mul_tsum_of_summable_norm ha hb]

theorem grid_cancel (t u v : ℝ) (w : Site) (h : w ∉ Set.range change) :
    grid t u v w + grid t (u-π) (v+π) w = 0 := by
  have hn : ∃ k : ℤ, w.2-w.1 = 2*k+1 := by
    have bad : w.2-w.1 ≠ 2*((w.2-w.1)/2) := by
      intro hc
      apply h
      exact ⟨((w.1+w.2)/2,(w.1-w.2)/2),by
        simp only [change,Prod.ext_iff]; omega⟩
    exact ⟨(w.2-w.1)/2,by omega⟩
  obtain ⟨k,hk⟩ := hn
  have hp : phase w (u-π) (v+π) = (phase w u v + π) + k*(2*π) := by
    have hr : (w.2:ℝ)-w.1 = 2*k+1 := by exact_mod_cast hk
    unfold phase
    linear_combination π * hr
  rw [grid,grid,hp,cos_add_int_mul_two_pi,cos_add_pi]
  ring

theorem grid_change (t u v : ℝ) (z : Site) :
    grid t u v (change z) + grid t (u-π) (v+π) (change z) =
      2 * (gauss t z * cos (phase z (u+v) (u-v))) := by
  have hp : phase (change z) (u-π) (v+π) = phase (change z) u v + (-z.2:ℤ)*(2*π) := by
    simp only [phase,change,Int.cast_add,Int.cast_neg,Int.cast_sub]
    ring
  have hq : phase (change z) u v = phase z (u+v) (u-v) := by
    simp only [phase,change,Int.cast_add,Int.cast_sub]
    ring
  have hr : radius t (change z) = gauss t z := by
    simp only [gauss, radius, ← exp_add, change,Int.cast_add,Int.cast_sub,q_cast]
    congr 1
    ring
  rw [grid,grid,hp,cos_add_int_mul_two_pi,hq,hr,← two_mul]

theorem split_theta {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    2 * theta t (u+v) (u-v) =
    waves (3*t) u * waves t v + waves (3*t) (u-π) * waves t (v+π) := by
  rw [← grid_tsum ht,← grid_tsum ht,← (grid_sum ht _ _).tsum_add (grid_sum ht _ _)]
  have hsub : Function.support (fun w => grid t u v w + grid t (u-π) (v+π) w) ⊆
      Set.range change := fun w hw => by
    by_contra he
    exact hw (grid_cancel t u v w he)
  rw [← change_injective.tsum_eq hsub]
  simp_rw [grid_change,tsum_mul_left]
  rfl

theorem split_peaks {t : ℝ} (ht : 0 < t) (h v : ℝ) :
    2 * theta t (π-h+v) (π-h-v) =
    scale (3*t) * scale t *
     (peaks (3*t) (π-h) * peaks t v + peaks (3*t) (-h) * peaks t (π+v)) := by
  rw [split_theta ht,show π-h-π = -h by ring, add_comm v π,
    waves_eq (show 0 < 3*t by positivity),waves_eq ht,
    waves_eq (show 0 < 3*t by positivity),waves_eq ht]
  ring

end Stripe.Poisson
