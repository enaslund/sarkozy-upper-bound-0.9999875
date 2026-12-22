module

public import Supplement.SelectedUpperRootHistoricalCollisionOrder
import all Supplement.SelectedUpperRootHistoricalCollisionOrder
public import Supplement.SelectedUpperRootHistoricalSignedCollision

/-! The earlier-neighbour profile also bounds the two-pin count. Higher
strata only use the full degree 20 and a finite geometric tail. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Ordered

open Finset Sarkozy.Extraction Sarkozy.F3Kernel Sarkozy.SpectralD Sarkozy.Labellings

private theorem earlier_card (c : Cut) (v : Fin 36) :
    (earlier c v).card = collisionB (physical c).halfGraph (rank c) (chart c v) := by
  have H : (earlier c v).map (chart c).toEmbedding = rowsAdj (physical c).halfGraph (chart c v) ∩
      univ.filter (fun u => rank c u < rank c (chart c v)) := by
    ext u
    obtain ⟨u,rfl⟩ := (chart c).surjective u
    simp only [earlier,mem_map_equiv,Equiv.symm_apply_apply,mem_filter,mem_univ,true_and,
      mem_inter,adj_true,rank,Equiv.symm_apply_apply]
  exact (card_map ..).symm.trans (congrArg Finset.card H)

theorem degree20 (c : Cut) (v : Site c) :
    rowsDeg0 (physical c).halfGraph v + collisionR (physical c).sgn v ≤ 20 := by
  rw [rowsDeg0_eq_full_nbrCount]
  cases c with
  | chamber =>
    exact (show ∀ u : Root.LL20.cut.Half,nbrCount Root.LL20.halfGraph (univ.erase u) u+(Root.LL20.Nset u).card ≤ 20 from
      by simp only [Root.nbrCount_eq Root.LL20 Root.LL20_G,Root.Nset_card_eq Root.LL20 Root.LL20_G]; decide +kernel) v
  | layer => exact Nat.add_le_add (Root.LL22_d0_le v) (Root.LL22_r_le v)

theorem two_pin (c : Cut) (v : Site c) :
    collisionTk (physical c).halfGraph (physical c).sgn (fun _ => rank c) 2 v ≤
      min 20 (profileAt c ((chart c).symm v)+1) := by
  obtain ⟨u,rfl⟩ := (chart c).surjective v
  rw [Equiv.symm_apply_apply]
  have hmax := degree20 c (chart c u)
  have hdata := profile_data c u
  obtain ⟨ha,hs⟩ := cards c u
  rw [ha,hs,earlier_card] at hdata
  simp only [collisionTk]
  omega

/-- For at most 36 strata and X ≤ 1/36, isolate the quadratic and cubic
powers. This does not need any floating-point evaluation of exp X. -/
theorem finite_tail {X V W : ℝ} (hx : 0≤X) (hX : X≤1/36) (hW : 0≤W)
    (f : ℕ → ℝ) (hn : ∀ k,0≤f k) (h2 : f 2≤V) (h3 : ∀ k,3≤k → f k≤W) :
    ∑ k ∈ Icc 2 36,f k*(X^k/(k.factorial:ℝ)) ≤ V*X^2+2*W*X^3 := by
  have hx1 : X≤1 := hX.trans (by norm_num)
  have unit (k : ℕ) : X^k/(k.factorial:ℝ) ≤ X^k := by
    apply div_le_self (pow_nonneg hx _)
    exact_mod_cast Nat.factorial_pos k
  have hu (k m : ℕ) (h : m≤k) : X^k≤X^m := pow_le_pow_of_le_one hx hx1 h
  have hp0 (k : ℕ) : 0≤X^k/(k.factorial:ℝ) := by positivity
  have hk2 : Icc 2 36 = insert 2 (insert 3 (Icc 4 36)) := by decide +kernel
  rw [hk2,sum_insert (by decide),sum_insert (by decide)]
  have hsmall : ∑ k ∈ Icc 4 36,f k*(X^k/(k.factorial:ℝ)) ≤ 33*(W*X^4) := by
    calc _ ≤ ∑ _k ∈ Icc 4 36,W*X^4 := sum_le_sum fun k hk => mul_le_mul
              (h3 k (by have := (mem_Icc.mp hk).1; omega))
              ((unit k).trans (hu k 4 (mem_Icc.mp hk).1)) (hp0 k) hW
         _ = _ := by rw [sum_const,show (Icc 4 36 : Finset ℕ).card=33 by decide,nsmul_eq_mul,Nat.cast_ofNat]
  have hquadratic := mul_le_mul h2 (unit 2) (hp0 2) ((hn 2).trans h2)
  have hcubic := mul_le_mul (h3 3 le_rfl) (unit 3) (hp0 3) hW
  have hx4 : 33*X^4 ≤ X^3 := by nlinarith only [mul_le_mul_of_nonneg_left hX (pow_nonneg hx 3), pow_nonneg hx 3]
  nlinarith only [hquadratic,hcubic,hsmall,mul_le_mul_of_nonneg_left hx4 hW]

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Ordered
