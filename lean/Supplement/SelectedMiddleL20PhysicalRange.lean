module

public import Supplement.SelectedMiddleL20ChamberCoupling

/-! The first variance estimate and the two-sided density range of the
normalized physical chamber row, including the paper's minimum of the two
variance estimates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Completions
open Finset Sarkozy.Cuts Sarkozy.InfluenceGlue Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.Labellings
open Sarkozy.Variance Sarkozy.Variance.RootMarginal
variable {p : ℕ} [Fact p.Prime]

private theorem source_pool (C : CoreT (ZMod p)) (s : Fin 4→ℤ) (hs : s=Odd.signs) :
    admissible C.val s (univ.image C.val)=Even.pool C := by
  subst s; ext v
  simp only [admissible,Even.pool,signedNbhd,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨_,h⟩; exact ⟨h 0,h 1,h 2,h 3⟩
  · intro h
    have he (k : Fin 4) : quadraticChar (ZMod p) (v-C.val k)=Odd.signs k := by
      fin_cases k <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
    refine ⟨?_,he⟩
    intro hv; obtain ⟨k,_,hk⟩ := mem_image.mp hv
    have H := he k
    rw [hk,sub_self,quadraticChar_zero] at H
    fin_cases k <;> norm_num [Odd.signs] at H

theorem even_range (hp : 4096≤p) (w : WeilBound (ZMod p)) (x : Space p) :
    ((p:ℝ)/16)^2*((1-upsTimes (q p) (r p))*(1-upsTimes (q p) (r p)-16*q p)) ≤ (even x).card ∧
    ((even x).card:ℝ) ≤ ((p:ℝ)/16)^2*(1+upsPlus (q p) (r p))^2 := by
  have H := even_pairs_bounds w x.1.val x.1.property.1 Odd.signs (fun i => by fin_cases i <;> decide)
    (Even.old x.2) (by exact card_le_two)
  dsimp only at H
  rw [source_pool _ _ rfl,ZMod.card] at H
  have hl := (factors hp).1.le
  rw [Even.cardinal]
  constructor
  · simpa only [Even.choices,upsTimes,q,r,mul_one_div] using H.2
      (by simpa only [upsTimes,q,r,mul_one_div] using hl)
  · simpa only [Even.choices,upsPlus,q,r,mul_one_div] using H.1

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem count_range (hp : 4096≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (b : PairT (ZMod p))
    (x : Space p) :
    lowerProd (q p) (r p) ≤ statistic b x ∧ statistic b x ≤ (1+upsPlus (q p) (r p))^2 := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hZ := odd_pos h3 hp w b
  have hr := count_bounds h3 (rootMarginal_aP_nonneg (q:=q p) (r:=r p)
    (by unfold q; positivity) (by unfold r; positivity) (factors hp).1) b x (per_label h3 hp w x.2)
  have ec := even_range hp w x
  have hD : 0<((odd b).card:ℝ)*((p:ℝ)/16)^2 := by positivity
  have A := mul_le_mul_of_nonneg_left ec.1 (mul_nonneg (factors hp).2.le hZ.le)
  have B := mul_le_mul_of_nonneg_left ec.2 hZ.le
  unfold statistic Sarkozy.Variance.RootMarginal.lowerProd; constructor
  · rw [le_div_iff₀ hD]; exact (by ring_nf at A ⊢; exact A.trans (by ring_nf at hr; exact hr.1))
  · rw [div_le_iff₀ hD]; exact hr.2.trans (B.trans_eq (by ring))

/-- Pointwise marginal density range and the stronger pairwise ratio. -/
theorem row_range (hp : 4096≤p) (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p)) (w : WeilBound (ZMod p)) :
    let R := Rp (q p) (r p)
    let T := recOp (L20Cap.halfLaw h6) (cutT h6) (fun _ => 1)
    (∀ x,R⁻¹≤T x ∧ T x≤R) ∧ ∀ x y,T x≤R*T y := by
  let μ := L20Cap.halfLaw h6
  let b : PairT (ZMod p) := Classical.choice inferInstance
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hq : 0<q p := by unfold q; positivity
  have hl := rootMarginal_lowerProd_pos hq (factors hp)
  have H := chiSq_density_range_of_counts μ.nonneg μ.total (N:=statistic b) hl
    (fun x => (count_range hp h3 w b x).1) (R:=Rp (q p) (r p)) (fun x => by
      rw [Rp,div_mul_cancel₀ _ hl.ne']; exact (count_range hp h3 w b x).2)
  dsimp only
  simp_rw [statistic_row h3 h6 b (odd_pos h3 hp w b)]
  exact H

theorem row_variance_range (hp : 4096≤p) (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p))
    (w : WeilBound (ZMod p)) :
    nrm (L20Cap.halfLaw h6) (fun x : Space p => recOp (L20Cap.halfLaw h6) (cutT h6) (fun _ => 1) x-1)^2 ≤
       (Rp (q p) (r p)-1)^2/Rp (q p) (r p) := by
  classical
  let μ := L20Cap.halfLaw (F:=ZMod p) h6
  let ν := Spectral.restrictLaw μ
  let b : PairT (ZMod p) := Classical.choice inferInstance
  let s (y : {x : Space p // 0<μ.weight x}) := statistic b y.val
  have hν : ∀ y,0<ν.weight y := fun y => y.property
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have H := rootMarginal_ii_first hν ν.total (N:=s) (q:=q p) (r:=r p) (K:=1) zero_lt_one
    (by unfold q; positivity) (factors hp) (fun y => by simpa only [div_one] using count_range hp h3 w b y.val)
  rw [chiSq_eq_density hν] at H
  simp_rw [rootMarginal_halfLaw_density hν] at H
  have hs : ν.expect s=μ.expect (statistic b) := Spectral.expect_restrict μ _
  change ν.expect (fun y => (s y/ν.expect s-1)^2)≤_ at H
  rw [hs] at H
  have hAll := (Spectral.expect_restrict μ (fun x => (statistic b x/μ.expect (statistic b)-1)^2)).symm.trans_le H
  rw [nrm_sq_expect]
  exact (μ.expect_congr (fun x => by rw [statistic_row h3 h6 b (odd_pos h3 hp w b) x])).trans_le hAll

theorem row_chiBar (hp : 4096≤p) (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p))
    (w : WeilBound (ZMod p)) (ao : Target.AhlgrenOno) :
    nrm (L20Cap.halfLaw h6) (fun x : Space p => recOp (L20Cap.halfLaw h6) (cutT h6) (fun _ => 1) x-1)^2 ≤
      chiBar (q p) (r p) := le_min (row_variance_range hp h3 h6 w) (row_variance h3 hp h6 w ao)

end Sarkozy.RecordInduction.MiddleRoot.L20.Completions
