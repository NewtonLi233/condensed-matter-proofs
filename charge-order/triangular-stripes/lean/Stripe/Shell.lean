import Stripe.Gaussian
import Stripe.DirectOrbit

/-!
# Exact rearrangement of the triangular Gaussian

The six permutations of a normalized triple of exponents give a three-
or six-point orbit, with a single exceptional orbit at the origin. The
two changes of summation order below use absolute convergence.
-/
noncomputable section
namespace Stripe
open Real Finset

namespace Shell

def key (w : Site) : ℕ × ℕ :=
  let m := w.1
  let n := w.2
  if 0 ≤ m then
    if 0 ≤ n then (m.toNat,n.toNat)
    else if 0 ≤ m+n then ((m+n).toNat,(-n).toNat)
    else ((-m-n).toNat,m.toNat)
  else
    if n ≤ 0 then ((-n).toNat,(-m).toNat)
    else if m+n ≤ 0 then (n.toNat,(-m-n).toNat)
    else ((-m).toNat,(m+n).toNat)

def cells (i j : ℕ) : Finset Site :=
  if i = 0 then
    if j = 0 then {0} else {(-(j:ℤ),0),(0,(j:ℤ)),((j:ℤ),-(j:ℤ))}
  else if j = 0 then {((i:ℤ),0),(0,-(i:ℤ)),(-(i:ℤ),(i:ℤ))}
  else {((i:ℤ),(j:ℤ)),((i:ℤ)+j,-(j:ℤ)),(-(j:ℤ),-(i:ℤ)),((j:ℤ),-(i:ℤ)-j),
      (-(i:ℤ)-j,(i:ℤ)),(-(i:ℤ),(i:ℤ)+j)}

set_option maxHeartbeats 2000000 in
theorem key_cells (w : Site) (i j : ℕ) : key w = (i,j) ↔ w ∈ cells i j := by
  rcases w with ⟨m,n⟩
  unfold key cells
  dsimp only
  split_ifs <;> simp only [mem_insert,mem_singleton,Prod.mk.injEq,Prod.mk_zero_zero,
    Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] <;> omega

theorem q_on (i j : ℕ) {w : Site} (h : w ∈ cells i j) :
    Q w = (Direct.shellQ i j : ℤ) := by
  unfold cells at h
  split_ifs at h <;> simp only [mem_insert,mem_singleton] at h
  · subst i; subst j; subst w; simp [Q,Direct.shellQ]
  · subst i; rcases h with rfl|rfl|rfl <;> simp [Q,Direct.shellQ]; ring
  · subst j; rcases h with rfl|rfl|rfl <;> simp [Q,Direct.shellQ]; ring
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Q,Direct.shellQ] <;> ring

theorem cos_sum (x y : ℝ) (i j : ℕ) (hn : i ≠ 0 ∨ j ≠ 0) :
    (∑ w ∈ cells i j, cos (phase w x y)) = (Direct.H (Direct.freq x y) i j).re := by
  unfold cells
  by_cases hi : i = 0
  · subst i
    have hj : 0 < j := by omega
    rw [if_pos rfl,if_neg hj.ne',Direct.H_right x y j hj]
    rw [sum_insert,sum_insert,sum_singleton,add_assoc]
    all_goals simp only [mem_insert,mem_singleton,Prod.mk.injEq]; omega
  rw [if_neg hi]
  by_cases hj : j = 0
  · subst j
    rw [if_pos rfl,Direct.H_left x y i (Nat.pos_of_ne_zero hi)]
    rw [sum_insert,sum_insert,sum_singleton,add_assoc]
    all_goals simp only [mem_insert,mem_singleton,Prod.mk.injEq]; omega
  rw [if_neg hj,Direct.H_both x y i j (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj)]
  rw [sum_insert,sum_insert,sum_insert,sum_insert,sum_insert,sum_singleton]
  · ac_rfl
  all_goals simp only [mem_insert,mem_singleton,Prod.mk.injEq]; omega

theorem by_key {α β : Type} [DecidableEq α] {f : α → ℝ} {z : ℝ} (hf : HasSum f z)
    (k : α → β) (F : β → Finset α) (he : ∀ a b, k a = b ↔ a ∈ F b) :
    HasSum (fun b => ∑ a ∈ F b, f a) z := by
  refine (hf.tsum_fiberwise k).congr_fun ?_
  intro b
  have eq : k ⁻¹' ({b} : Set β) = (F b : Set α) := by ext a; exact he a b
  rw [eq]
  exact (Finset.tsum_subtype (F b) f).symm

def part (t x y : ℝ) (u : ℕ × ℕ) : ℝ :=
  exp (-t) ^ Direct.shellQ u.1 u.2 * (Direct.H (Direct.freq x y) u.1 u.2).re

theorem cells_sum (t x y : ℝ) (i j : ℕ) :
    (∑ w ∈ cells i j, gauss t w * cos (phase w x y)) =
      (if (i,j) = ((0,0) : ℕ × ℕ) then 1 else 0) + part t x y (i,j) := by
  by_cases hz : (i,j) = ((0,0) : ℕ × ℕ)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    simp [cells,gauss,Q,phase,part,Direct.H00]
  have hn : i ≠ 0 ∨ j ≠ 0 := by simp only [Prod.mk.injEq] at hz; omega
  rw [if_neg hz,zero_add]
  change _ = exp (-t) ^ Direct.shellQ i j * (Direct.H (Direct.freq x y) i j).re
  rw [← cos_sum x y i j hn,mul_sum]
  apply sum_congr rfl
  intro w hw
  rw [gauss,q_on i j hw,Int.cast_natCast,mul_comm (-t),exp_nat_mul]

def diag (d : ℕ) : Finset (ℕ × ℕ) :=
  (range (d+1)).image fun i => (i,d-i)

theorem diag_iff (u : ℕ × ℕ) (d : ℕ) : u.1 + u.2 = d ↔ u ∈ diag d := by
  simp only [diag,mem_image,mem_range,Prod.ext_iff]
  exact ⟨fun h => ⟨u.1,by omega,rfl,by omega⟩,by rintro ⟨i,h,he,hf⟩; omega⟩

end Shell
open Shell

theorem theta_eq_direct (t x y : ℝ) (ht : 0 < t) :
    Stripe.theta t x y = Stripe.Direct.theta (Real.exp (-t)) (Stripe.Direct.freq x y) := by
  have h0 : HasSum (fun w => gauss t w * cos (phase w x y)) (theta t x y) :=
    (theta_summable ht x y).hasSum
  have hc := by_key h0 key (fun u => cells u.1 u.2) (fun w u => key_cells w u.1 u.2)
  have hs : HasSum (fun u : ℕ × ℕ => (if u = (0,0) then 1 else 0) + part t x y u)
      (theta t x y) := hc.congr_fun (fun u => (cells_sum t x y u.1 u.2).symm)
  have hu : HasSum (fun u : ℕ × ℕ => if u = (0,0) then (1:ℝ) else 0) 1 :=
    hasSum_ite_eq _ _
  have hp : HasSum (part t x y) (theta t x y - 1) := (hs.sub hu).congr_fun (fun _ => by simp)
  have hd := by_key hp (fun u => u.1+u.2) Shell.diag diag_iff
  have h : HasSum (Direct.shell (exp (-t)) (Direct.freq x y)) (theta t x y - 1) := by
    refine hd.congr_fun (fun d => ?_)
    rw [Shell.diag,sum_image]
    · rfl
    · intro a _ b _ h
      exact congrArg Prod.fst h
  rw [Direct.theta,h.tsum_eq]
  ring

end Stripe
