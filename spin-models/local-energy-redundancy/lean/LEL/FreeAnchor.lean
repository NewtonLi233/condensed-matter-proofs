import LEL.Lower
import LEL.CanonDefs

/-!
# Removing the marked-origin assumption

A translation of a finite orbit cannot map the entire orbit into itself.
If the boundary is small enough, one such escaping site lies in the overlap.
Marking this site instead of the origin costs at most |G|+1 bits.
-/
noncomputable section
namespace LEL
open Finset
open scoped Classical

variable {S : Patch} {G : Finset Sym}

def siteOrbit (G : Finset Sym) (p : Site) : Patch := G.image (fun g : Sym => g p)

theorem PointGroup.siteOrbit_move (H : PointGroup S G) {p q t : Site}
    (hq : q ∈ siteOrbit G p) (ht : t ∈ siteOrbit G q) : t ∈ siteOrbit G p := by
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hq
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨_,H.mul _ hg _ hk,rfl⟩

theorem escape_orbit (H : PointGroup S G) {v : Site} (hv : v ≠ 0)
    (hbig : G.card * (S.card - (overlap S v).card) < S.card) :
    ∃ p ∈ overlap S v, p + v ∉ siteOrbit G p := by
  by_contra! h
  let D := S \ overlap S v
  have hcover : S ⊆ G.biUnion (fun g : Sym => D.image g.symm) := by
    intro p hp
    have hex : ∃ q ∈ siteOrbit G p, q ∉ overlap S v := by
      by_contra! hf
      have sub : shift (siteOrbit G p) v ⊆ siteOrbit G p := by
        intro t ht
        obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
        exact H.siteOrbit_move hq (h q (hf q hq))
      have eq := eq_of_subset_of_card_le sub (by
        unfold shift
        rw [card_image_of_injective _ (add_left_injective v)])
      have hn : (siteOrbit G p).Nonempty := ⟨p,mem_image.mpr ⟨_,H.one,rfl⟩⟩
      exact hv (shift_inj hn (eq.trans (shift_zero _).symm))
    obtain ⟨q,hq,hout⟩ := hex
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hq
    have hgd : g p ∈ D := mem_sdiff.mpr ⟨(H.stable g hg p).mpr hp,hout⟩
    exact mem_biUnion.mpr ⟨g,hg,mem_image.mpr ⟨_,hgd,g.symm_apply_apply _⟩⟩
  apply not_le.mpr hbig
  calc
    S.card ≤ _ := (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ _g ∈ G, D.card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by
      rw [sum_const,smul_eq_mul]
      have hd : D.card + (overlap S v).card = S.card :=
        card_sdiff_add_card_eq_card (filter_subset _ _)
      congr 1
      omega

theorem dimD_escape (H : PointGroup S G) {v p : Site} (hp : p ∈ overlap S v)
    (hout : p + v ∉ siteOrbit G p) :
    2^((overlap S v).card - (G.card+1)) ≤ dimD S G * G.card := by
  let exclude := insert p (shift (siteOrbit G p) (-v))
  let B := overlap S v \ exclude
  let family := B.powerset.image (insert p)
  let keys := family.image (orbitOf G)
  have hc : exclude.card ≤ G.card + 1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right
      (card_image_le.trans (show (siteOrbit G p).card ≤ G.card from card_image_le)) _)
  have hb : (overlap S v).card - (G.card+1) ≤ B.card :=
    (Nat.sub_le_sub_left hc _).trans (le_card_sdiff _ _)
  have hf : family.card = 2^B.card := by
    unfold family
    rw [card_image_of_injOn, card_powerset]
    have hn (A : Patch) (ha : A ∈ B.powerset) : p ∉ A := fun h =>
      (mem_sdiff.mp (mem_powerset.mp ha h)).2 (mem_insert_self ..)
    intro A ha C hC e
    have ee := congrArg (fun t : Patch => t.erase p) e
    simpa only [erase_insert (hn A ha),erase_insert (hn C hC)] using ee
  have ht : family.card ≤ keys.card * G.card := by
    have sub : family ⊆ keys.biUnion id :=
      fun A ha => mem_biUnion.mpr ⟨_,mem_image_of_mem (orbitOf G) ha,H.self_mem A⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _ ∈ keys, G.card := by
        apply sum_le_sum
        intro R hR
        obtain ⟨A,_,rfl⟩ := mem_image.mp hR
        exact card_image_le (s := G) (f := fun g : Sym => A.image g)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have hdim : keys.card ≤ dimD S G := by
    apply dimD_ge_witnesses H p
    intro R
    obtain ⟨A,hA,he⟩ := mem_image.mp R.property
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hA
    have hsub : insert p X ⊆ overlap S v := by
      intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact hp
      · exact (mem_sdiff.mp (mem_powerset.mp hX h)).1
    have h1 : insert p X ⊆ S := hsub.trans (filter_subset _ _)
    have h2 : shift (insert p X) v ⊆ S := by
      intro y hy
      obtain ⟨x,h,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp (hsub h)).2
    refine ⟨⟨_,mem_powerset.mpr h1⟩,⟨_,mem_powerset.mpr h2⟩,he,⟨v,rfl⟩,mem_insert_self ..,?_⟩
    intro g hg heq
    obtain ⟨x,hx,e⟩ := mem_image.mp heq
    have hgp : g p ∈ siteOrbit G p := mem_image_of_mem (fun g : Sym => g p) hg
    rcases mem_insert.mp hx with rfl|hx'
    · exact hout (e.symm ▸ hgp)
    · apply (mem_sdiff.mp (mem_powerset.mp hX hx')).2
      exact mem_insert_of_mem (mem_image.mpr ⟨_,hgp,by rw [← e]; simp⟩)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans ?_
  rw [← hf]
  exact ht.trans (Nat.mul_le_mul_right _ hdim)

theorem free_anchor_bound (H : PointGroup S G) (v : Site) (hn : v ≠ 0) :
    2 ^ (S.card - G.card * (S.card - (overlap S v).card) - (G.card+1)) ≤
      (dimD S G + 1) * G.card := by
  have hg : 1 ≤ G.card := card_pos.mpr ⟨_,H.one⟩
  by_cases hbig : G.card * (S.card - (overlap S v).card) < S.card
  · obtain ⟨p,hp,hout⟩ := escape_orbit H hn hbig
    have hi := Nat.mul_le_mul_right (S.card - (overlap S v).card) hg
    rw [one_mul] at hi
    refine le_trans ?_ ((dimD_escape H hp hout).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    apply Nat.pow_le_pow_right (by decide)
    omega
  · rw [Nat.sub_eq_zero_of_le (le_of_not_gt hbig), Nat.zero_sub, pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.ne_of_gt hg))

end LEL
