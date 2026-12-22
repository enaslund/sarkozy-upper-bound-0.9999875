module

public import Supplement.SelectedMiddleCoherentLayerTriangleSupports
public import Supplement.SelectedMiddleCoherentLayerSoftMass
public import Sarkozy.PartV.CoherentDiagonalSplit

/-! The 18 local two-sided traces cancel exactly on fully injective glues.
In the soft product their only contribution is on collisions. All deleted
evaluations and one-sided diagonal traces have a separate uniform bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.BlockAdapter

variable {p : ℕ} [Fact p.Prime]

noncomputable def traceSum (D : Dictionary) (x y : L21.Half→ZMod p) :=
  dictionaryEval D (fun S=>trace S (L21.cut.glue x y)/(p:ℝ))

noncomputable def auxiliaryMean (x y : L21.Half→ZMod p) :=
  (∑ z, (dictionaryEval dictionary39 (fun S=>evaluation S (L21.cut.glue x y) z))^2)/(p:ℝ)

theorem local_traces_zero (h2 : p≠2) (x y : L21.Half→ZMod p) (hx : Function.Injective x) (hy : Function.Injective y)
    (dis : Disjoint (univ.image x) (univ.image y)) : traceSum layerLocalPairs x y=0 := by
  have inj := glue_injective_of_disjoint x y hx hy dis
  have e (sc : Support × ℚ) (hsc : sc∈layerLocalPairs) :
      (sc.2:ℝ)*(trace sc.1 (L21.cut.glue x y)/(p:ℝ))=(sc.2:ℝ)*(-1/(p:ℝ)) := by
    rw [trace_pair h2 _ (layer_local_shapes.1 sc hsc).1 _ inj.injOn]
  unfold traceSum dictionaryEval
  rw [List.map_congr_left e,List.sum_map_mul_right]
  have h := congrArg (fun t : ℚ => (t:ℝ)) layer_local_shapes.2.2.2
  simp only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_zero] at h
  rw [h,zero_mul]

theorem local_trace_abs (x y : L21.Half→ZMod p) : |traceSum layerLocalPairs x y|≤16/75 := by
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply (abs_dictionaryEval_le _ _).trans
  calc _ ≤ (layerLocalPairs.map fun sc=>|(sc.2:ℝ)|).sum := by
            apply List.sum_le_sum;intro sc _
            have t : |trace sc.1 (L21.cut.glue x y)/(p:ℝ)|≤1 := by
              rw [abs_div,abs_of_pos pp,div_le_one pp]
              exact trace_unrestricted _ _
            simpa only [mul_one] using mul_le_mul_of_nonneg_left t (abs_nonneg (sc.2:ℝ))
       _ = _ := by
         have h := congrArg (fun t : ℚ => (t:ℝ)) layer_local_shapes.2.2.1
         simpa only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat] using h

theorem local_trace_form (hp : 2^45≤p) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f g) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ (fun x y => Cx.prodKer L21.cut x y*traceSum layerLocalPairs x y) f g|≤
      (52/(p:ℝ))*nrm μ f*nrm μ g := by
  intro μ
  have nn (x y : L21.Half→ZMod p) : 0≤Cx.collKer L21.cut x y := by
    unfold Cx.collKer;split
    · rfl
    · exact prodKer_nonnegative _ _
  have d := dominated_support μ (fun x y=>Cx.prodKer L21.cut x y*traceSum layerLocalPairs x y) (fun x y=>(16/75:ℝ)*Cx.collKer L21.cut x y) (fun x y=>mul_nonneg (by norm_num) (nn x y))
    (fun x y hx hy=>by
      rw [abs_mul,abs_of_nonneg (prodKer_nonnegative _ _)]
      unfold Cx.collKer
      split_ifs with dis
      · rw [local_traces_zero (by omega) x y (Spectral.injective_of_halfLaw_ne_zero L21.cut hn hx)
          (Spectral.injective_of_halfLaw_ne_zero L21.cut hn hy) dis]
        norm_num
      · exact (mul_le_mul_of_nonneg_left (local_trace_abs x y) (prodKer_nonnegative x y)).trans_eq (mul_comm _ _)) f g
  rw [PositiveRoots.kernelForm_smul] at d
  have c := (le_abs_self _).trans (coll_form hn hp w (fun x=>|f x|) (fun y=>|g y|))
  rw [norm_abs,norm_abs] at c
  refine d.trans ((mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ)≤16/75)).trans ?_)
  have nn' : 0≤(p:ℝ)⁻¹*nrm μ f*nrm μ g := by positivity [nrm_nonneg μ f,nrm_nonneg μ g]
  change (16/75:ℝ)*(240/(p:ℝ)*nrm μ f*nrm μ g)≤52/(p:ℝ)*nrm μ f*nrm μ g
  simp only [div_eq_mul_inv]
  linarith only [nn']

noncomputable def diagonalResidual (x y : L21.Half→ZMod p) :=
  auxiliaryMean x y - 13/75 - traceSum layerLocalPairs x y - traceSum layerCrossedTraces x y

theorem diagonal_residual_pointwise (h2 : p≠2) (x y : L21.Half→ZMod p) (hx : Function.Injective x) (hy : Function.Injective y) :
    |diagonalResidual x y|≤26/(p:ℝ) := by
  let c := L21.cut.glue x y
  have L : Set.InjOn c {v | cutSide true v=true} := by
    dsimp only [c];rw [glue_chart]
    exact joinHalves_injOn_left _ _ _ (hx.comp (chartEquiv true).symm.injective)
  have R : Set.InjOn c {v | cutSide true v=false} := by
    dsimp only [c];rw [glue_chart]
    exact joinHalves_injOn_right _ _ _ (hy.comp (chartEquiv false).symm.injective)
  have e := auxiliary_diagonal_split_error h2 true c L R
  rw [layer_two_sided_eval,layer_split_two_sided] at e
  change |auxiliaryMean x y-(13/75+(8/75:ℝ)/(p:ℝ)+(traceSum layerLocalPairs x y+traceSum layerCrossedTraces x y))|≤_ at e
  have q0 : 0≤(p:ℝ)⁻¹ := by positivity
  rw [abs_le] at e ⊢
  unfold diagonalResidual
  simp only [div_eq_mul_inv] at e ⊢
  constructor <;> linarith only [e.1,e.2,q0]

theorem residual_form (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f g) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ (fun x y=>Cx.prodKer L21.cut x y*diagonalResidual x y) f g|≤
      (6760/(p:ℝ))*nrm μ f*nrm μ g := by
  intro μ
  have d := dominated_support μ (fun x y=>Cx.prodKer L21.cut x y*diagonalResidual x y)
    (fun x y => (26/(p:ℝ))*Cx.prodKer L21.cut x y) (fun x y=>mul_nonneg (by positivity) (prodKer_nonnegative x y))
    (fun x y hx hy=>by
      rw [abs_mul,abs_of_nonneg (prodKer_nonnegative _ _)]
      exact (mul_le_mul_of_nonneg_left (diagonal_residual_pointwise (by omega) x y
        (Spectral.injective_of_halfLaw_ne_zero L21.cut hn hx) (Spectral.injective_of_halfLaw_ne_zero L21.cut hn hy))
        (prodKer_nonnegative _ _)).trans_eq (mul_comm _ _)) f g
  rw [PositiveRoots.kernelForm_smul] at d
  have c := (le_abs_self _).trans (soft_norm hp h3 w hn (fun x=>|f x|) (fun y=>|g y|))
  rw [norm_abs,norm_abs] at c
  exact d.trans ((mul_le_mul_of_nonneg_left c (by positivity)).trans_eq (by ring))

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
