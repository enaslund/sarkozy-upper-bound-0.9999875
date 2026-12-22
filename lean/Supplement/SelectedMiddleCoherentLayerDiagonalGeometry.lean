module

public import Sarkozy.PartV.CoherentDiagonalCollection
public import Sarkozy.PartV.CoherentDictionaryGeometry

/-! The diagonal of the auxiliary character pair in the layer chart. Collection
leaves exactly eighteen uncrossed supports that meet both halves; each has one
vertex in each half. Their total absolute coefficient is 16/75. -/
@[expose] public section
namespace Sarkozy.PartV.CoherentDictionary

/-- A support has coordinates on opposite triangles in the two half labels. -/
def LayerCrossed (S : Support) : Prop :=
  ((layer S 0 ∩ evenTriangle).Nonempty ∧ (layer S 1 ∩ oddTriangle).Nonempty) ∨
    ((layer S 1 ∩ evenTriangle).Nonempty ∧ (layer S 0 ∩ oddTriangle).Nonempty)

instance (S : Support) : Decidable (LayerCrossed S) := by unfold LayerCrossed; infer_instance

def layerTwoSided : Dictionary := diagonalBlocks.flatten.filter
  (fun sc => decide ((sc.1.Nonempty ∧ ¬OneSided true sc.1) ∧ sc.2 ≠ 0))

def layerLocalPairs : Dictionary := layerTwoSided.filter (fun sc => decide (¬ LayerCrossed sc.1))
def layerCrossedTraces : Dictionary := layerTwoSided.filter (fun sc => decide (LayerCrossed sc.1))

theorem layer_two_sided_eval (f : Support → ℝ) :
    dictionaryEval (twoSidedRaw true) f = dictionaryEval layerTwoSided f := by
  have h := diagonal_blocks_eval (fun S => if S.Nonempty ∧ ¬OneSided true S then f S else 0)
  rw [←dictionaryEval_filter,←dictionaryEval_filter] at h
  rw [layerTwoSided,dictionaryEval_nonzero_filter diagonalBlocks.flatten
    (fun S => S.Nonempty ∧ ¬OneSided true S) f]
  exact h.symm

theorem layer_split_two_sided (f : Support → ℝ) :
    dictionaryEval layerTwoSided f =
      dictionaryEval layerLocalPairs f + dictionaryEval layerCrossedTraces f := by
  unfold layerLocalPairs layerCrossedTraces
  generalize layerTwoSided = D
  induction D with
  | nil => simp [dictionaryEval]
  | cons sc D ih =>
    by_cases h : LayerCrossed sc.1 <;> simp [dictionaryEval,h] at ih ⊢ <;> linarith only [ih]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem layer_local_shapes :
    (∀ sc ∈ layerLocalPairs, sc.1.card=2 ∧ (layer sc.1 0).card=1 ∧ (layer sc.1 1).card=1) ∧
    layerLocalPairs.length=18 ∧ (layerLocalPairs.map (fun sc => |sc.2|)).sum=16/75 ∧
    (layerLocalPairs.map Prod.snd).sum=0 := by
  decide +kernel

end Sarkozy.PartV.CoherentDictionary
