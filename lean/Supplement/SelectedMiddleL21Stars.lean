module

public import Supplement.SelectedMiddleL21CoverData
public import Sarkozy.PositiveRoots.CoherentProductInputs
public import Sarkozy.Cuts.NormSums
public import Sarkozy.SpectralD.GraphLawBridge
public import Sarkozy.SpectralD.WeilStars
public import Sarkozy.SecondOrder.StarBudgets
public import Sarkozy.SpectralD.CxBridge

/-! The degree-two physical layer cut has twenty-four stars. Each star is a
raw field-character feature composed with an isometric coordinate pullback. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L21
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.Recentering Sarkozy.SpectralC
open Sarkozy.SpectralC.TwoLabel Sarkozy.SpectralD Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ} [Fact p.Prime]

private theorem raw_norm (w : WeilBound (ZMod p)) (hp3 : p%4=3)
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) (S : Finset Half)
    (hS : S.Nonempty) (h2 : S.card ≤ 2) (F : ZMod p → ℝ) :
    nrm (cut.halfLaw hne) (rawStarMap S F) ≤ (2*rp p)*nrm (fieldLaw p) F := by
  let μ := cut.halfLaw hne
  let ν := fieldLaw p
  let F₀ := center ν F
  have hr0 : 0 ≤ rp p := by unfold rp; positivity
  have h0 := rawStarMap_mean_zero_sq hp3 μ (graphWeight_inv cut.halfGraph (cut.half_nonempty hne))
    (graphWeight_inj cut.halfGraph (cut.half_nonempty hne)) S hS F₀ (expect_center ν F)
  have h₀ : nrm μ (rawStarMap S F₀) ≤ rp p * nrm ν F₀ := by
    apply nrm_le_of_sq_le _ _ hr0
    rw [nrm_sq_expect,nrm_sq_expect,rp_sq]
    exact h0
  have hMean : nrm μ (starMean S) ≤ rp p := by
    have hsq : μ.expect (fun x => starMean S x ^ 2) ≤ (rp p)^2 := by
      calc _ ≤ μ.expect (fun _ => (rp p)^2) := by
               unfold FiniteLaw.expect
               refine sum_le_sum fun x _ => ?_
               by_cases hx : μ.weight x = 0
               · simp [hx]
               apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
               have h := abs_starMean_le w hS x (Spectral.injective_of_halfLaw_ne_zero cut hne hx).injOn
               have b : (S.card:ℝ)-1 ≤ 1 := by exact_mod_cast (show (S.card:ℤ)-1 ≤ 1 by omega)
               simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _)
                 (h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right b hr0)) 2)
           _ = _ := μ.expect_const _
    rw [← nrm_sq_expect] at hsq
    exact (abs_le_of_sq_le_sq' hsq hr0).2
  have split : rawStarMap S F = fun x => rawStarMap S F₀ x + ν.expect F * starMean S x := by
    funext x
    unfold rawStarMap
    dsimp only [F₀,center]
    rw [show (fieldLaw p).expect (fun z => StarMatrix.psi S z x * (F z - ν.expect F)) =
        (fieldLaw p).expect (fun z => StarMatrix.psi S z x * F z) -
        (fieldLaw p).expect (fun z => StarMatrix.psi S z x * ν.expect F) by
      simp_rw [mul_sub,FiniteLaw.expect_sub]]
    rw [FiniteLaw.expect_mul_const,starMean_expect_psi]
    ring
  rw [split]
  refine (nrm_add_le μ _ _).trans ?_
  rw [nrm_smul]
  have A := h₀.trans (mul_le_mul_of_nonneg_left (nrm_center_le ν F) hr0)
  have B := mul_le_mul (abs_expect_le_nrm ν F) hMean (nrm_nonneg _ _) (nrm_nonneg _ _)
  linarith only [A,B]

private theorem col_factor (k : Half) (S : Finset Half) (x y : Half → ZMod p) :
    Spectral.colChar cut k S x y = Spectral.starCoef (p:=p) cut k S * StarMatrix.psi S (y k) x := by
  unfold Spectral.colChar Spectral.starCoef StarMatrix.psi
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by simp only [map_mul,Int.cast_mul,chiRe]

private theorem row_norm (w : WeilBound (ZMod p)) (hp3 : p%4=3)
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) (k : Half) (S : Finset Half)
    (hS : S.Nonempty) (h2 : S.card ≤ 2) (g : (Half → ZMod p) → ℝ) :
    let μ := cut.halfLaw hne
    nrm μ (recOp μ (Spectral.rowChar cut k S) g) ≤ (2*rp p)*nrm μ g := by
  intro μ
  let K := fun (x : Half → ZMod p) (z : ZMod p) => StarMatrix.psi S z x
  let T := recAdj μ K g
  have hT : nrm (fieldLaw p) T ≤ (2*rp p)*nrm μ g := nrm_recAdj_le μ (fieldLaw p) K
    (by unfold rp; positivity) (raw_norm w hp3 hne S hS h2) g
  have hcoord : nrm μ (fun x => T (x k)) = nrm (fieldLaw p) T := by
    unfold nrm Recentering.ip
    exact congrArg Real.sqrt (graphLaw_vertex_uniform cut.halfGraph (cut.half_nonempty hne) k (fun z => T z * T z))
  have h : recOp μ (Spectral.rowChar cut k S) g = fun y => (Spectral.starCoef (p:=p) cut k S) * T (y k) := by
    funext y
    simp only [recOp,Spectral.rowChar_swap,col_factor,mul_assoc,FiniteLaw.expect_const_mul]
    rfl
  rw [h,nrm_smul,hcoord]
  exact ((mul_le_mul_of_nonneg_right (Spectral.starCoef_abs_le cut k S) (nrm_nonneg _ _)).trans_eq (one_mul _)).trans hT

private theorem col_norm (w : WeilBound (ZMod p)) (hp3 : p%4=3)
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) (k : Half) (S : Finset Half)
    (hS : S.Nonempty) (h2 : S.card ≤ 2) (g : (Half → ZMod p) → ℝ) :
    let μ := cut.halfLaw hne
    nrm μ (recOp μ (Spectral.colChar cut k S) g) ≤ (2*rp p)*nrm μ g := by
  intro μ
  have h := nrm_recAdj_le μ μ (Spectral.rowChar cut k S) (by unfold rp; positivity)
    (row_norm w hp3 hne k S hS h2) g
  rw [show recOp μ (Spectral.colChar cut k S) g = recAdj μ (Spectral.rowChar cut k S) g by
    funext x; simp only [recAdj,recOp,Spectral.rowChar_swap]]
  exact h

theorem physical_stars (w : WeilBound (ZMod p)) (hp3 : p%4=3)
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) (u : EuclideanSpace ℝ (Half → ZMod p)) :
    ‖Spectral.starOp cut hne u‖ ≤ 48*rp p*‖u‖ := by
  let μ := cut.halfLaw hne
  have hr0 : 0 ≤ 48*rp p := by unfold rp; positivity
  apply Cx.kernelOp_norm_le_of_expect μ _ hr0 _ u
  intro g
  let C := fun k : Half => (cut.Nset k).powerset.filter (fun S => S.Nonempty)
  let R := fun k : Half => (cut.Nset k).powerset.filter (fun S => 2≤S.card)
  let B := 2*rp p*nrm μ g
  have h2 : ∀ k : Half,(cut.Nset k).card = 2 := by decide +kernel
  have cs : ∀ k, (C k).card=3 := by decide +kernel
  have rs : ∀ k, (R k).card=1 := by decide +kernel
  have hc : Fintype.card Half = 6 := by decide +kernel
  have cols (k : Half) : nrm μ (fun x => ∑ S ∈ C k,recOp μ (Spectral.colChar cut k S) g x) ≤ 3*B := by
    apply (nrm_sum_le μ _ _).trans
    calc _ ≤ ∑ _ ∈ C k, B := sum_le_sum fun S h => col_norm w hp3 hne k S
           (mem_filter.mp h).2 ((card_le_card (mem_powerset.mp (mem_filter.mp h).1)).trans_eq (h2 k)) g
         _ = 3*B := by simp [cs,nsmul_eq_mul]
  have rows (k : Half) : nrm μ (fun x => ∑ S ∈ R k,recOp μ (Spectral.rowChar cut k S) g x) ≤ B := by
    apply (nrm_sum_le μ _ _).trans
    calc _ ≤ ∑ _ ∈ R k, B := sum_le_sum fun S h => row_norm w hp3 hne k S
           (card_pos.mp (by have := (mem_filter.mp h).2; omega)) ((card_le_card (mem_powerset.mp (mem_filter.mp h).1)).trans_eq (h2 k)) g
         _ = B := by simp [rs]
  have h := nrm_add_le μ (fun x => ∑ k, ∑ S ∈ C k,recOp μ (Spectral.colChar cut k S) g x)
      (fun x => ∑ k, ∑ S ∈ R k,recOp μ (Spectral.rowChar cut k S) g x)
  have a := (nrm_sum_le μ univ _).trans (sum_le_sum fun k _ => cols k)
  have b := (nrm_sum_le μ univ _).trans (sum_le_sum fun k _ => rows k)
  have htot := h.trans (add_le_add a b)
  simp only [sum_const,card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat] at htot
  have hk : recOp μ (Spectral.starKer cut) g = fun x =>
      (∑ k, ∑ S ∈ C k,recOp μ (Spectral.colChar cut k S) g x) +
      ∑ k,∑ S ∈ R k,recOp μ (Spectral.rowChar cut k S) g x := by
    funext x
    simp only [recOp,Spectral.starKer,C,R,add_mul,sum_mul,FiniteLaw.expect_add,FiniteLaw.expect_sum]
  have hn : nrm μ (recOp μ (Spectral.starKer cut) g) ≤ 48*rp p*nrm μ g := by
    rw [hk]; dsimp only [B] at htot; linarith only [htot]
  have hs := pow_le_pow_left₀ (nrm_nonneg _ _) hn 2
  rw [mul_pow,nrm_sq_expect,nrm_sq_expect] at hs
  exact hs

end Sarkozy.RecordInduction.MiddleRoot.L21
