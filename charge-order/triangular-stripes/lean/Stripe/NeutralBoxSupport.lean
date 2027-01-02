import Stripe.NeutralBoxHeat
import Stripe.BoxPositive

/-!
# Transfer of trigonometric support to open boxes

The torus is used in two different ways. First embed any fixed real
field in an expanding empty torus to obtain the exact open quadratic
inequality. Then compare only six short correlations with the torus
of the original side. No tail or first moment enters the surface cost.
-/
noncomputable section
namespace Stripe.NeutralBox
open Real Finset Filter Topology BoxPositive

def shell (d : ℤ) (P : Site → ℝ) := P (d,0) + P (0,d) + P (d,-d)

def edge (n : ℕ) (d : ℤ) := shell d (boundaryFrac n)

def localForm (c a b : ℝ) (P : Site → ℝ) :=
  c*P 0 + 2*a*shell 1 P + b*(3*P 0 - shell 2 P)

theorem torus_free {V : Site → ℝ} {c a b : ℝ} (hs : Summable V)
    (hc : ∀ x y, c + a*nn x y + b*defect x y ≤ symbol V x y)
    {L : ℕ} [NeZero L] (f : Cell L → ℝ) :
    c*corr f 0 + 2*a*NN f + b*(defects f/2) ≤ energy V f := by
  have hid (k : Cell L) :
      mass f k * (c + a*nn (mode k.1) (mode k.2) + b*defect (mode k.1) (mode k.2)) =
      c*mass f k + a*(mass f k * nn (mode k.1) (mode k.2)) +
        b*(mass f k * defect (mode k.1) (mode k.2)) := by ring
  have hu := Finset.sum_le_sum (s := univ) (fun (k : Cell L) _ =>
      mul_le_mul_of_nonneg_left (hc (mode k.1) (mode k.2)) (mass_nonneg f k))
  simp only [hid,Finset.sum_add_distrib,← Finset.mul_sum,total_mass,mass_nn,mass_defect,
    ← energy_fourier hs] at hu
  linarith only [hu]

theorem local_torus {L : ℕ} [NeZero L] (f : Cell L → ℝ) (c a b : ℝ) :
    localForm c a b (fun v => corr f (red L v)) =
      c*corr f 0 + 2*a*NN f + b*(defects f/2) := by
  simp only [localForm,shell,NN,defects,diffSq_eq,red,Prod.fst_zero,Prod.snd_zero,
    Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,Prod.mk_zero_zero]
  ring

theorem open_free {V : Site → ℝ} {c a b : ℝ} (hs : Summable V)
    (hc : ∀ x y, c + a*nn x y + b*defect x y ≤ symbol V x y)
    (n : ℕ) (η : Site → ℝ) :
    localForm c a b (openCorr n η) / boxVolume n ≤ openEnergy n V η := by
  refine ge_of_tendsto (BoxPositive.energy_limit n η hs) ?_
  filter_upwards [corr_eventually n η 0,corr_eventually n η (1,0),corr_eventually n η (0,1),
    corr_eventually n η (1,-1),corr_eventually n η (2,0),corr_eventually n η (0,2),
    corr_eventually n η (2,-2)] with m h0 h1 h2 h3 h4 h5 h6
  apply div_le_div_of_nonneg_right _ (boxVolume_pos n).le
  refine le_trans ?_ (torus_free hs hc (embed n η m))
  rw [←local_torus]
  simp only [localForm,shell,h0,h1,h2,h3,h4,h5,h6,le_refl]

theorem centered_boundary {η : Site → ℝ} (h : BinaryField η) (n : ℕ) (v : Site) :
    |openCorr n (openContrast n η) v / boxVolume n -
      corr (contrast (restrictBox n η)) (red (n+1) v) / boxVolume n| ≤ boundaryFrac n v := by
  let c := openContrast n η
  let f := contrast (restrictBox n η)
  have hf : f = restrictBox n c := by
    funext x
    unfold f c contrast
    rw [density_restrict]
    rfl
  have hc (x y : Site) : |c x * c y| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (contrast_bound h n x) (abs_nonneg _) (contrast_bound h n y)
  unfold corr
  rw [sum_on_box n]
  let F := fun x => if x+v ∈ boxSites n then c x * c (x+v) else 0
  let G := fun x => f (red (n+1) x) * f (red (n+1) x + red (n+1) v)
  apply boxMean_boundary n v F G
  · intro x hx hv
    simp only [F,G,hf,if_pos hv,← red_add_box,restrictBox,Function.comp_apply,
      boxPoint_red n hx, boxPoint_red n hv]
  · intro x hx
    unfold F G
    simp only [hf,restrictBox,Function.comp_apply,boxPoint_red n hx]
    split
    · rename_i hv
      rw [← red_add_box,boxPoint_red n hv,sub_self,abs_zero]
      norm_num
    · rw [zero_sub,abs_neg]
      exact hc _ _

theorem shell_bound {η : Site → ℝ} (h : BinaryField η) (n : ℕ) (d : ℤ) :
    |shell d (openCorr n (openContrast n η)) / boxVolume n -
      shell d (fun v => corr (contrast (restrictBox n η)) (red (n+1) v)) / boxVolume n| ≤
      edge n d := by
  have h1 := abs_le.mp (centered_boundary h n (d,0))
  have h2 := abs_le.mp (centered_boundary h n (0,d))
  have h3 := abs_le.mp (centered_boundary h n (d,-d))
  simp only [edge,shell,add_div,abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

theorem edge_le (n : ℕ) (d : ℤ) :
    edge n d ≤ 4*(d.natAbs:ℝ)/((n+1:ℕ):ℝ) := by
  have h (v : Site) := min_le_right (1:ℝ)
    (((v.1.natAbs+v.2.natAbs:ℕ):ℝ)/((n+1:ℕ):ℝ))
  unfold edge shell boundaryFrac
  refine (add_le_add (add_le_add (h (d,0)) (h (0,d))) (h (d,-d))).trans_eq ?_
  simp only [Int.natAbs_zero,Int.natAbs_neg,Nat.cast_add,Nat.cast_zero]
  ring

theorem center_at_zero {η : Site → ℝ} (h : BinaryField η) (n : ℕ) :
    openCorr n (openContrast n η) 0 / boxVolume n =
      corr (contrast (restrictBox n η)) (red (n+1) 0) / boxVolume n := by
  have hb := centered_boundary h n 0
  rw [show boundaryFrac n 0 = 0 by simp [boundaryFrac],abs_nonpos_iff,sub_eq_zero] at hb
  exact hb

theorem centered_free {V η : Site → ℝ} {c a b : ℝ} (hs : Summable V)
    (hc : ∀ x y, c + a*nn x y + b*defect x y ≤ symbol V x y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : BinaryField η) (n : ℕ) :
    (c*corr (contrast (restrictBox n η)) 0 + 2*a*NN (contrast (restrictBox n η)) +
      b*(defects (contrast (restrictBox n η))/2)) / boxVolume n -
      2*a*edge n 1 - b*edge n 2 ≤ openEnergy n V (openContrast n η) := by
  rw [←local_torus]
  refine le_trans ?_ (open_free hs hc n _)
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (shell_bound h n 1)).1
    (mul_nonneg (by norm_num : (0:ℝ)≤2) ha)
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (shell_bound h n 2)).2 hb
  simp only [localForm,add_div,mul_div_assoc,sub_div,center_at_zero h]
  linarith only [h1,h2]

end Stripe.NeutralBox
