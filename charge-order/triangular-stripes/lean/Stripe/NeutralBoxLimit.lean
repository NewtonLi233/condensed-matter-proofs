import Stripe.NeutralBoxBound

/-!
# Thermodynamic lower estimate without any periodicity assumption

An eventual inequality is used so that even sequences with arbitrarily
large positive energies are covered. The occupations may vary with size.
-/
noncomputable section
namespace Stripe
open Real Filter Topology
variable {s ν : ℝ} {η : Site → ℝ} {u : ℕ → Site → ℝ}

def neutralBulk (s ν : ℝ) :=
  neutralFloor s ν + neutralSlope s * (nnFloor ν + ν - 4*ν^2)

def neutralSurface (s : ℝ) (n : ℕ) :=
  (4*neutralSlope s + 16*neutralConstant s) / ((n+1:ℕ):ℝ)

theorem neutral_box_surface (hs : 0 < s) (h : BinaryField η) (n : ℕ) :
    neutralBulk s (openDensity n η) - neutralSurface s n +
      neutralConstant s * openDefects n η ≤ neutralOpenEnergy s n η := by
  have h1 := (le_div_iff₀ (boxVolume_pos n)).mpr (show nnFloor (openDensity n η) *
      boxVolume n ≤ NN (restrictBox n η) by
    rw [mul_comm,←density_restrict]
    exact NN_bound (h.restrict n))
  have ha := mul_le_mul_of_nonneg_left h1 (neutralSlope_pos hs).le
  have hb := mul_le_mul_of_nonneg_left (openDefects_le n η) (neutralConstant_pos hs).le
  unfold neutralBulk neutralSurface
  linear_combination neutral_box_bound hs h n + ha + hb

theorem neutralBulk_eq (s : ℝ) (hd : commensurate ν) : neutralBulk s ν = neutralFloor s ν := by
  have hx : nnFloor ν + ν - 4*ν^2 = 0 := by
    rcases hd with rfl|rfl|rfl <;> norm_num [nnFloor,max_def]
  rw [neutralBulk,hx,mul_zero,add_zero]

theorem neutralSurface_limit (C : ℝ) :
    Tendsto (fun n : ℕ => C/((n+1:ℕ):ℝ)) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := C)).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem neutral_box_limit (s : ℝ)
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 ν)) :
    Tendsto (fun n => neutralBulk s (openDensity n (u n)) - neutralSurface s n)
      atTop (𝓝 (neutralBulk s ν)) := by
  have hc : Continuous (neutralBulk s) := by
    unfold neutralBulk neutralFloor nnFloor
    fun_prop
  simpa only [sub_zero,Function.comp_def,neutralSurface] using
    ((hc.tendsto ν).comp hd).sub (neutralSurface_limit (4*neutralSlope s + 16*neutralConstant s))

theorem neutral_box_liminf_penalty (hs : 0 < s) (h : ∀ n, BinaryField (u n))
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 ν)) (hc : commensurate ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, neutralFloor s ν + neutralConstant s * openDefects n (u n) - ε ≤
      neutralOpenEnergy s n (u n) := by
  have hl := neutral_box_limit s hd
  rw [neutralBulk_eq s hc] at hl
  filter_upwards [hl.eventually_const_lt (sub_lt_self _ hε)] with n hn
  linarith only [hn,neutral_box_surface hs (h n) n]

theorem neutral_box_liminf (hs : 0 < s) (h : ∀ n, BinaryField (u n))
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 ν)) (hc : commensurate ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, neutralFloor s ν - ε ≤ neutralOpenEnergy s n (u n) := by
  filter_upwards [neutral_box_liminf_penalty hs h hd hc hε] with n hn
  linarith only [hn,mul_nonneg (neutralConstant_pos hs).le (openDefects_nonneg n (u n))]

theorem neutral_box_defects_vanish (hs : 0 < s) (h : ∀ n, BinaryField (u n))
    (hd : Tendsto (fun n => openDensity n (u n)) atTop (𝓝 ν)) (hc : commensurate ν)
    (he : Tendsto (fun n => neutralOpenEnergy s n (u n)) atTop (𝓝 (neutralFloor s ν))) :
    Tendsto (fun n => openDefects n (u n)) atTop (𝓝 0) := by
  have hl := neutral_box_limit s hd
  rw [neutralBulk_eq s hc] at hl
  have ht := (he.sub hl).div_const (neutralConstant s)
  rw [sub_self,zero_div] at ht
  refine squeeze_zero (fun n => openDefects_nonneg n (u n)) ?_ ht
  intro n
  rw [le_div_iff₀ (neutralConstant_pos hs)]
  linarith only [neutral_box_surface hs (h n) n]

end Stripe
