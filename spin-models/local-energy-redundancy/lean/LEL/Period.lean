import LEL.HexResults
import LEL.Thermo

/-!
# An explicit period for the covariance and Hamiltonian tests

The argument of Torus n is the period minus one. A radius-r hexagon
has coordinate diameters 2r. Every side length at least 4r+1 distinguishes
all relative coordinates of two sites.
-/
noncomputable section
namespace LEL

theorem bounded_differences {n r : ℕ} (hn : 4*r ≤ n)
    (a b c d : ℤ) (ha : -(r:ℤ) ≤ a ∧ a ≤ (r:ℤ))
    (hb : -(r:ℤ) ≤ b ∧ b ≤ (r:ℤ)) (hc : -(r:ℤ) ≤ c ∧ c ≤ (r:ℤ))
    (hd : -(r:ℤ) ≤ d ∧ d ≤ (r:ℤ))
    (e : ((a-b : ℤ) : ZMod (n+1)) = ((c-d : ℤ) : ZMod (n+1))) :
    a-b = c-d := by
  have hv := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp e)
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by omega)
  omega

theorem hex_separates (r n : ℕ) (hn : 4*r ≤ n) : Separates (hex r) n := by
  intro a ha b hb c hc d hd h
  rw [hex_mem,abs_le,abs_le] at ha hb hc hd
  apply Prod.ext
  · exact bounded_differences hn _ _ _ _ ha.1 hb.1 hc.1 hd.1 (congrArg Prod.fst h)
  · exact bounded_differences hn _ _ _ _ ha.2.1 hb.2.1 hc.2.1 hd.2.1 (congrArg Prod.snd h)

theorem hex_test (r : ℕ) (f : Land (hex r)) :
    NullEnergy f ↔ ∀ σ, total f (4*r) σ = 0 :=
  single_torus_test f (hex_separates r _ le_rfl)

theorem C6_covariance (r n : ℕ) (hn : 4*r ≤ n) :
    (Module.finrank ℝ (LinearMap.ker
      (covarianceMap n (structureLabel (hex r) cSix))) : ℤ) = closedC r / 6 + 1 := by
  rw [orbit_covariance_nullity (hexC r) (hex_separates r n hn),
    Nat.cast_add,Nat.cast_one,C6_integer]

theorem D6_covariance (r n : ℕ) (hn : 4*r ≤ n) :
    (Module.finrank ℝ (LinearMap.ker
      (covarianceMap n (structureLabel (hex r) dSix))) : ℤ) = closedD r / 12 + 1 := by
  rw [orbit_covariance_nullity (hexD r) (hex_separates r n hn),
    Nat.cast_add,Nat.cast_one,D6_integer]

end LEL
