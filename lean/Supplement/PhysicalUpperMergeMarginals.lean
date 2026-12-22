module

public import Supplement.PhysicalUpperMergePerturbation
public import Supplement.PhysicalUpperMergeDirect

/-! The reindexed six-query laws restore both full old block marginals.
This holds also when the two field permutations differ. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Rename
open Finset Sarkozy.F7Repair Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.Extraction Nine.Soft Nine.Soft.Stars.Insertion
variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
  (hne : UpperNonempty pr) {a b : FType}

def Preserves (D : FieldLaw pr hne a b) : Prop :=
  ∀ k : Fin 2,∀ f : test pr a b,
    D.law.expect (fun y => f (layerOf y k))=(original pr hne a b).expect (fun y => f (layerOf y k))

theorem preserves_renamed (D : FieldLaw pr hne a b) (h : Preserves pr hne D)
    (e : Fin 2 → Equiv.Perm (Sites a b)) (single)
    (glob : ∀ k,IsAutomorphism (fieldGraph a b (Fin 2)) (onLayers fun _ => e k)) :
    Preserves pr hne (D.renamed pr hne e single) := by
  intro k f
  change (D.law.map _).expect _=_
  rw [FiniteLaw.expect_map]
  exact (h k (permute pr (e k) f)).trans (blockGraphLaw_expect_auto pr _ _ _ (glob k) (fun z => f (layerOf z k)))

theorem preserves_original (a b : FType) : Preserves pr hne (originalField pr hne a b) := fun _ _ => rfl

private theorem both_marginals {A : ι → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
    (P Q : ∀ i,FiniteLaw (A i × A i)) (m : ∀ i,FiniteLaw (A i))
    (hP : ∀ i a,mX (P i) a=(m i).weight a ∧ mY (P i) a=(m i).weight a)
    (hQ : ∀ i a,mX (Q i) a=(m i).weight a ∧ mY (Q i) a=(m i).weight a)
    (f : (∀ i,A i) → ℝ) :
    ((blockLaw P).expect (fun z => f (fun i => (z i).1))=(blockLaw Q).expect (fun z => f (fun i => (z i).1))) ∧
      ((blockLaw P).expect (fun z => f (fun i => (z i).2))=(blockLaw Q).expect (fun z => f (fun i => (z i).2))) := by
  have left (S : ∀ i,FiniteLaw (A i × A i)) (h : ∀ i a,mX (S i) a=(m i).weight a ∧ mY (S i) a=(m i).weight a) :
      (blockLaw S).expect (fun z => f (fun i => (z i).1))=(blockLaw m).expect f := by
    simpa only [blockForm,mul_one] using left_marginal S m h f
  have right (S : ∀ i,FiniteLaw (A i × A i)) (h : ∀ i a,mX (S i) a=(m i).weight a ∧ mY (S i) a=(m i).weight a) :
      (blockLaw S).expect (fun z => f (fun i => (z i).2))=(blockLaw m).expect f := by
    have e := Nine.Strict.pairChart.symm.sum_comp (fun z : ∀ i,A i × A i => (blockLaw S).weight z*f (fun i => (z i).2))
    rw [FiniteLaw.expect,←e,Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl;intro y _
    change (∑ x:∀ i,A i,(∏ i,(S i).weight (x i,y i))*f y)=_
    rw [←sum_mul,←Fintype.prod_sum (fun i a => (S i).weight (a,y i))]
    change (∏ i,mY (S i) (y i))*f y=(∏ i,(m i).weight (y i))*f y
    simp only [(h _ _).2]
  exact ⟨(left P hP).trans (left Q hQ).symm,(right P hP).trans (right Q hQ).symm⟩

set_option maxHeartbeats 1200000 in
theorem strict_preserves [∀ i,Nonempty (Nine.Strict.Half (ZMod (pr i)))] [∀ i,Nonempty (Nine.Strict.Full (ZMod (pr i)))]
    (φ : Nine.Strict.Pattern) (hp : ∀ i,2^47≤pr i) (h3 : ∀ i,pr i%4=3) :
    Preserves pr hne (ofLayer pr hne (Nine.Strict.fieldLaw pr hne φ hp h3)) := by
  intro k f
  let P := fun i => Nine.Strict.repaired φ (hp i) (h3 i)
  let Q := fun i => Nine.Strict.oldPair (pr i)
  let m := fun i => FiniteLaw.uniform (Nine.Strict.Half (ZMod (pr i)))
  have h := both_marginals P Q m (fun i x => Nine.Strict.new_coupling φ (hp i) (h3 i) x)
    (fun _ x => Nine.Strict.old_coupling x) (Nine.Strict.physicalTest pr f)
  change (Nine.Strict.fieldLaw pr hne φ hp h3).law.expect _=(recOld pr hne (.S,.S)).expect _
  erw [Nine.Strict.new_field_law,Nine.Strict.old_field_law,FiniteLaw.expect_map,FiniteLaw.expect_map]
  fin_cases k
  · exact h.1
  · exact h.2

set_option maxHeartbeats 1200000 in
theorem soft_preserves {k : Fin 3} (φ : Nine.Pat (st k)) (hc : upperFate (ordinary (st k) φ)=.changed)
    (hp : ∀ i,2^47≤pr i) (h3 : ∀ i,pr i%4=3) (w : Target.Weil) (h4 : ∀ i,FourCycleBound (pr i)) :
    Preserves pr hne (ofLayer pr hne (correctedField pr hne φ hc hp h3 w h4)) := by
  intro l f
  let hn i := hne.one (st k).1.field (st k).2.field i
  let hn₂ i := hne.two (st k).1.field (st k).2.field i
  let P i := chosen (hp i) (h3 i) w (h4 i) (hn i) (hn₂ i) φ hc
  have h := both_marginals (fun i => (P i).pair) (fun i => originalPair (hn₂ i)) (fun i => oldMarginal (hn₂ i))
    (fun i x => ⟨(P i).left x,(P i).right x⟩) (fun i x => original_marginals (hn₂ i) x) (blockTest pr f)
  change (correctedField pr hne φ hc hp h3 w h4).law.expect _=(recOld pr hne (st k)).expect _
  erw [corrected_field_law,original_field_law,FiniteLaw.expect_map,FiniteLaw.expect_map]
  fin_cases l
  · exact h.1
  · exact h.2

end Sarkozy.RecordInduction.UpperRepair.Rename
