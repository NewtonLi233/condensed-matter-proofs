import Stripe.KDirect
import Stripe.PoissonBound

/-!
# The Gaussian at a triangular deep hole

Index reciprocal translates by the full lattice instead of two rectangular
cosets. In the chart (x,y) = (π−h+v,π−h−v), write w = π/3−v.
The corner K corresponds to h=w=0.
-/
noncomputable section
namespace Stripe.K
open Real Poisson

def meshFn : Site ⊕ Site → Site
  | .inl z => (z.1+z.2,z.1-z.2)
  | .inr z => (z.1+z.2,z.1-z.2+1)

def mesh : Site ⊕ Site ≃ Site := Equiv.ofBijective meshFn (by
  constructor
  · intro a b he
    rcases a with ⟨x,y⟩|⟨x,y⟩ <;> rcases b with ⟨s,t⟩|⟨s,t⟩ <;>
      simp only [meshFn,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq] at he ⊢ <;> omega
  · rintro ⟨x,y⟩
    rcases Int.emod_two_eq_zero_or_one (x+y) with h|h
    · exact ⟨Sum.inl ((x+y)/2,(x-y)/2),by simp only [meshFn,Prod.mk.injEq];omega⟩
    · exact ⟨Sum.inr ((x+y-1)/2,(x-y+1)/2),by simp only [meshFn,Prod.mk.injEq];omega⟩)

def pa (z : Site) : ℝ := 1 - z.1 - z.2
def pb (z : Site) : ℝ := 1 - 3*((z.1:ℝ)-z.2)

def distK (z : Site) : ℝ := π^2*(3*pa z^2 + pb z^2)/9

def dd (h w : ℝ) : ℝ := h^2/3 + w^2

def linearK (z : Site) (h w : ℝ) : ℝ := 2*π/3*(pa z*h + pb z*w)

def term (t h w : ℝ) (z : Site) : ℝ :=
  exp (-distK z/t) * exp ((linearK z h w - dd h w)/t)

def turn : Equiv.Perm Site where
  toFun z := (1-z.1+z.2,1-z.1)
  invFun z := (1-z.2,z.1-z.2)
  left_inv z := by simp only [Prod.ext_iff];omega
  right_inv z := by simp only [Prod.ext_iff];omega

theorem term_even (t h w : ℝ) (z : Site) :
    term t h w (mesh (.inl z)) =
    peak (3*t) (π-h) z.1 * peak t (π/3-w) z.2 := by
  change term t h w (z.1+z.2,z.1-z.2) = _
  simp only [term,peak,← exp_add,linearK,distK,pa,pb,dd,Int.cast_add,Int.cast_sub]
  congr 1
  ring

theorem term_odd (t h w : ℝ) (z : Site) :
    term t h w (mesh (.inr z)) =
    peak (3*t) (-h) z.1 * peak t (π+(π/3-w)) z.2 := by
  change term t h w (z.1+z.2,z.1-z.2+1) = _
  simp only [term,peak,← exp_add,linearK,distK,pa,pb,dd,Int.cast_add,Int.cast_sub,Int.cast_one]
  congr 1
  ring

theorem term_factors {t : ℝ} (ht : 0 < t) (h w : ℝ) :
    Summable ((term t h w ∘ mesh) ∘ Sum.inl) ∧
    Summable ((term t h w ∘ mesh) ∘ Sum.inr) := by
  have h3 : 0 < 3*t := by positivity
  simp only [Function.comp_def,term_even,term_odd]
  exact ⟨(peak_sum h3 _).mul_of_nonneg (peak_sum ht _)
      (fun n => (peak_pos n).le) (fun n => (peak_pos n).le),
    (peak_sum h3 _).mul_of_nonneg (peak_sum ht _)
      (fun n => (peak_pos n).le) (fun n => (peak_pos n).le)⟩

theorem term_sum {t : ℝ} (ht : 0 < t) (h w : ℝ) : Summable (term t h w) :=
  (mesh.summable_iff).mp (Summable.sum _ (term_factors ht h w).1 (term_factors ht h w).2)

theorem full_peaks {t : ℝ} (ht : 0 < t) (h v : ℝ) :
    theta t (π-h+v) (π-h-v) = pref t * ∑' z, term t h (π/3-v) z := by
  have h3 : 0 < 3*t := by positivity
  obtain ⟨he,ho⟩ := term_factors ht h (π/3-v)
  rw [theta_chart ht,← mesh.tsum_eq (term t h (π/3-v))]
  have hh := Summable.tsum_sum (f := term t h (π/3-v) ∘ mesh) he ho
  simp only [Function.comp_def,term_even,term_odd,sub_sub_cancel] at hh
  rw [hh]
  unfold peaks
  rw [tsum_mul_tsum_of_summable_norm ((peak_sum h3 _).norm) ((peak_sum ht _).norm),
      tsum_mul_tsum_of_summable_norm ((peak_sum h3 _).norm) ((peak_sum ht _).norm)]

theorem full_K {t : ℝ} (ht : 0 < t) :
    theta t Kx Ky = pref t * ∑' z, term t 0 0 z := by
  have h := full_peaks ht 0 (π/3)
  rwa [sub_self,show π-0+π/3=Kx by rw [Kx]; ring,
    show π-0-π/3=Ky by rw [Ky];ring] at h

theorem thetaK_pos {t : ℝ} (ht : 0 < t) : 0 < theta t Kx Ky := by
  rw [full_K ht]
  exact mul_pos (pref_pos ht) ((term_sum ht 0 0).tsum_pos
    (fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le) 0 (mul_pos (exp_pos _) (exp_pos _)))

end Stripe.K
