module

public import Supplement.SelectedMiddleCoherentLayerMatchData
public import Supplement.SelectedMiddleCoherentLayerMatchAuxiliary

/-! Identify the matching coordinates with the twelve directed physical
edges and the actual two halves of each glued score trace. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD Sarkozy.L20Cap
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.SpectralC.TwoLabel

def vertexCode (a : Bool × Fin 6) : Vertex := ((a.2.val:ℕ),if a.1 then 1 else 0)
private noncomputable def vertexIndex : (Bool × Fin 6) ≃ Vertex :=
  Equiv.ofBijective vertexCode (by decide +kernel)

noncomputable def edgePair (e : Fin 12) : L21.Edge := (L21.v (codeEdge e).1,L21.v (codeEdge e).2)
theorem physical_edges : L21.cut.crossPairs=univ.image edgePair := by decide +kernel
theorem edges_injective : Function.Injective edgePair := by decide +kernel
theorem codes_injective : Function.Injective codeEdge := by decide +kernel

variable {p : ℕ} [Fact p.Prime]
noncomputable def labels : (L21.Half→ZMod p) ≃ (Fin 6→ZMod p) where
  toFun x i := x (L21.v i)
  invFun y i := y ((Equiv.ofBijective L21.v MiddlePrimeInputs.halfAt21_bij).symm i)
  left_inv x := by funext i;exact congrArg x ((Equiv.ofBijective L21.v MiddlePrimeInputs.halfAt21_bij).apply_symm_apply i)
  right_inv y := by funext i;exact congrArg y ((Equiv.ofBijective L21.v MiddlePrimeInputs.halfAt21_bij).symm_apply_apply i)

omit [Fact p.Prime] in
theorem glue_code (b : Bool) (i : Fin 6) (x y : L21.Half→ZMod p) :
    L21.cut.glue x y (vertexCode (b,i))=if b then labels y i else labels x i := by
  cases b
  · exact Cx.glue_half L21.cut x y (L21.v i).property
  · have eq : vertexCode (true,i)=L21.cut.cut.flip (L21.v i).val := by fin_cases i <;> rfl
    rw [eq];exact Cx.glue_flip L21.cut x y (L21.v i)

theorem unit_trace (S : Support) (x y : L21.Half→ZMod p) :
    trace S (L21.cut.glue x y)/(p:ℝ) =
      ip (fieldLaw p) (rawFeature (halfFeature false S) (labels x)) (rawFeature (halfFeature true S) (labels y)) := by
  have he (t : ZMod p) : evaluation S (L21.cut.glue x y) t =
      rawFeature (halfFeature false S) (labels x) t*rawFeature (halfFeature true S) (labels y) t := by
    have eq : evaluation S (L21.cut.glue x y) t=∏ v,if v∈S then chi (t-L21.cut.glue x y v) else 1 := by
      rw [←prod_filter];simp [evaluation]
    rw [eq,←vertexIndex.prod_comp]
    change (∏ a : Bool × Fin 6,if vertexCode a∈S then chi (t-L21.cut.glue x y (vertexCode a)) else 1)=_
    simp only [Fintype.prod_prod_type,Fintype.prod_bool,glue_code,ite_true,Bool.false_eq_true,ite_false,
      rawFeature,halfFeature,decide_eq_true_eq]
    rw [mul_comm]
    rfl
  change (∑ t,evaluation S (L21.cut.glue x y) t)/(p:ℝ)=_
  simp only [he,ip,fieldLaw,FiniteLaw.expect_uniform,ZMod.card]

theorem transfer_cube (hp : 2^24≤p) (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (K : (Fin 6→ZMod p)→(Fin 6→ZMod p)→ℝ) {c : ℝ} (hc : 0≤c) (hK : Bound (cube p (Fin 6)) (cube p (Fin 6)) K c) :
    Bound (L21.cut.halfLaw hn) (L21.cut.halfLaw hn) (fun x y=>K (labels x) (labels y)) (65*c) := by
  let μ := L21.cut.halfLaw hn
  let ν := U (L21.Half→ZMod p)
  let d := fun x=>μ.weight x/ν.weight x
  have pos x : 0<ν.weight x := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have deq x : μ.weight x=d x*ν.weight x := (div_mul_cancel₀ _ (pos x).ne').symm
  have d0 x : 0≤d x := div_nonneg (μ.nonneg x) (pos x).le
  have d65 x : d x≤65 := (div_le_iff₀ (pos x)).mpr (physical_cube_density p hp w hn x)
  intro f g
  have h := kernelForm_density_le μ ν μ ν (fun x y=>K (labels x) (labels y)) hc deq deq d0 d0 d65 d65
    (bound_reindex labels labels K hK) f g
  norm_num at h
  linarith only [h]

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
