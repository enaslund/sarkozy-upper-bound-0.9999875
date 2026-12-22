module

public import Supplement.SelectedMiddleL20SchurPrice
public import Sarkozy.L20Cap.RectangleActual

/-! Specialize the 42 certified extraction classes of the eight-edge rectangle at each selected prime. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.Cuts
open RectangleCertificate (partition recordOf)

noncomputable def nonstarPrice (p : ℕ) := ∑ c ∈ partition,
  (Real.sqrt p)⁻¹^(recordOf c).k*leafCoef G6 D20Z p 6 Ex8 c (recordOf c)

theorem extraction_small {p : ℕ} (hp : 2^24≤p) : leafEhat G6 p 6<1 := by
  have hP : (16777216:ℝ)≤p := by exact_mod_cast hp
  have h := leafEhat_anti G6 (n:=6) (by norm_num : (0:ℝ)<16777216) hP
  apply h.trans_lt
  rw [leafEhat,RectangleCertificate.half_max_degree]
  norm_num [coarseError,coarseH,show Real.sqrt 16777216=4096 by rw [show (16777216:ℝ)=4096^2 by norm_num,Real.sqrt_sq (by norm_num)]]

theorem nonstar_nonneg {p : ℕ} (hp : 2^24≤p) : 0≤nonstarPrice p := by
  apply sum_nonneg; intro c _
  apply mul_nonneg (by positivity)
  unfold leafCoef
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (pow_nonneg (sub_nonneg.mpr (extraction_small hp).le) _)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem rectangle_nonstar (h3 : p%4=3) (hp : 2^24≤p) (w : Target.Weil) (four : Target.FourCycle) (g : PairT (ZMod p)→ℝ) :
    nrm coreLaw (fun C => pairLaw.expect (fun b => Nrect C b*g b))≤nonstarPrice p*nrm pairLaw g := by
  have h6 : 6≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hn := injLabellings_G6_nonempty (F:=ZMod p) h6
  apply hN_of_X1 (JointRows.PaleyGauss.chi_neg_one h3) h6 hn (nonstar_nonneg hp) _ g
  intro f h
  have hς : ∀ i j,D20Z i j=0 ∨ D20Z i j=1 ∨ D20Z i j= -1 := by decide +kernel
  have he : ∀ e ∈ Ex8,D20Z e.1 e.2≠0 := by decide +kernel
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have B := sk_soft_extraction_leaf_partition_g (weilBound_of_target w p (by omega)) (by omega : p≠2)
    (DLK.fourCycleBound four (by omega)) G6 D20Z hς D20Z_antisymm hn (by simp : Fintype.card (Fin 6)≤6) Ex8 he
    partition RectangleCertificate.partition_exact recordOf RectangleCertificate.recordOf_valid hp0 le_rfl
    (extraction_small hp) (fun _ => 1) (fun _ => by simp) f h
  simpa only [nonstarPrice,nrm,ip,pow_two,K6,one_mul] using B

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
