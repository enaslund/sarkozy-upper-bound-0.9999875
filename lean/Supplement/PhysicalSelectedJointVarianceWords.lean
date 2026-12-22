module

public import Supplement.PhysicalSelectedJointVariance

/-! Evaluate native zero-marginal fold and matching words against their variance
diagonal, with the independent half-law subtracted before taking the selection price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.TheoremC Sarkozy.BlockFrame
  Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.MiddleRefinement Sarkozy.BlockSpecPaper
  Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.RecordInduction.BlockClosing
  Sarkozy.Comparison Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.SignedComponents
  Sarkozy.ClassInputsPaper Sarkozy.ClassBoundsPaper Sarkozy.EnvelopeSteps Sarkozy.Functional Sarkozy.MainTarget
  Sarkozy.TheoremCBlock Sarkozy.EnvelopeEnergiesPaper
open scoped Topology

/-- Eligible record indices of one scale atom. The old law witnesses both the
actual half marginals and its centred spectral norm at the selected price. -/
structure NativeVariancePool {X T : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (Δ : T → SlotMeasure X) (D : T → ChangeType → SlotMeasure X) where
  entries : Finset T
  cap : T → ℝ
  weight : T → (Slot → X) → ℝ
  zero : ∀ t ∈ entries,ZeroMarginals reservedCut (Δ t)
  record : ∀ t ∈ entries,RecordLawIs (weight t) (D t) (cap t)
  moment : ∀ t ∈ entries,∀ e,RecordMoment (D t e) params.densityExponent
  cap_le : ∀ t ∈ entries,cap t ≤ 1/2000

theorem NativeVariancePool.law {X T : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {Δ : T → SlotMeasure X} {D : T → ChangeType → SlotMeasure X} (P : NativeVariancePool Δ D)
    (t) (ht : t ∈ P.entries) : RecordLawAt (D t) (P.cap t) := ⟨_,P.record t ht⟩

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A)
local notation "CL₀" => Family.comparison (PrefixFamily.toFamily (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices))

noncomputable def NativeVariancePool.empty {X T : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (Δ : T → SlotMeasure X) (D : T → ChangeType → SlotMeasure X) : NativeVariancePool Δ D where
  entries := ∅
  cap _ := 0
  weight _ _ := 0
  zero _ h := (notMem_empty _ h).elim
  record _ h := (notMem_empty _ h).elim
  moment _ h := (notMem_empty _ h).elim
  cap_le _ h := (notMem_empty _ h).elim

theorem ArmRealization.exists_eq {T X : Type} [DecidableEq T] {S : Finset T} {w : T → X → ℝ}
    {f : Fin 2 → X → ℝ} (r : ArmRealization S w f) {t} (ht : t ∈ S) : ∃ j,w t=f j := by
  obtain ⟨v,_,hv,hw⟩ := r
  rw [←hv] at ht
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  exact ⟨j,hw j⟩

/-- The matching tags of one native pool. The equality of their prices is
sitewise and holds separately for symmetric and skew changes. -/
structure NativeMatchingTags {X T : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {Δ : T → SlotMeasure X} {D : T → ChangeType → SlotMeasure X}
    (P : NativeVariancePool Δ D) (π : T → ChangeType → ℝ) (fold matching : Fin 2 → (Slot → X) → ℝ) (κ : ℝ) where
  tag : Fin 2 → T
  injective : Function.Injective tag
  mem : ∀ j,tag j∈P.entries
  weight : ∀ j,P.weight (tag j)=matching j
  cap : ∀ j,P.cap (tag j)=κ
  price : ∀ j k e,π (tag j) e=π (tag k) e
  complete : ∀ t∈P.entries,(∃ k,P.weight t=fold k) ∨ ∃ j,t=tag j

/-- At a block site the native variance pool also identifies every selected
weight with the old graph law for its true fold or matching orientation. -/
noncomputable def orientedBlockVariancePool (L : ℕ) (b : Blk) :
    let a : ScaleAtom L := .inl (.inr b)
    {P : NativeVariancePool ((CL₀).Δ L a) ((CL₀).D L a) //
      (∀ t∈P.entries,(∃ i,blockSite b=.inl i) ∧
        ((∃ j,P.weight t=oldFoldRow hW b j) ∨ (∃ j,P.weight t=oldMatchingRow hW b j))) ∧
      ∀ i,blockSite b=.inl i → Nonempty (NativeMatchingTags P ((CL₀).πt L a) (oldFoldRow hW b)
        (oldMatchingRow hW b) (3/((blockLeast b:ℝ)-3)))} := by
  classical
  cases hs : blockSite b with
  | inr i => exact ⟨NativeVariancePool.empty _ _,fun _ ht => (notMem_empty _ ht).elim,fun _ he => by cases he⟩
  | inl i =>
      let R := middleVarianceArms (hMR := hMR) (hFour := hFour) U b i hs
      let c (t) := if t ∈ R.fold then ChosenMiddle.foldVarianceCap i else 3/((blockLeast b:ℝ)-3)
      let w (t) := if t ∈ R.fold then R.foldWeight t else R.matchingWeight t
      refine ⟨⟨R.fold ∪ R.matching,c,w,fun t ht => (mem_union.mp ht).elim (R.fold_zero t) (R.matching_zero t),?_,
        fun t ht => (mem_union.mp ht).elim (R.fold_moment t) (R.matching_moment t),?_⟩,?_,?_⟩
      · intro t ht
        rcases mem_union.mp ht with hf|hm
        · have hc : c t = ChosenMiddle.foldVarianceCap i := ite_eq_left hf
          rw [hc,show w t = R.foldWeight t from ite_eq_left hf]
          exact R.fold_record t hf
        · have hnf : t ∉ R.fold := fun hft => disjoint_left.mp R.separate hft hm
          have hc : c t = 3/((blockLeast b:ℝ)-3) := ite_eq_right hnf
          rw [hc,show w t = R.matchingWeight t from ite_eq_right hnf]
          exact R.matching_record t hm
      · intro t _
        dsimp only [c]
        split_ifs
        · exact ChosenMiddle.foldVarianceCap_le i
        · have hb : (6003:ℝ) ≤ blockLeast b := by exact_mod_cast (show 6003 ≤ 2^24 by decide).trans (two_pow_24_le_blockLeast b)
          exact (div_le_iff₀ (by linarith only [hb])).mpr (by linarith only [hb])
      · intro t ht
        refine ⟨⟨i,rfl⟩,?_⟩
        have hrows := (matchedMiddleVarianceArms (hMR:=hMR) (hFour:=hFour) U b i hs).property
        by_cases hf : t∈R.fold
        · exact Or.inl ((hrows.1.exists_eq hf).imp fun j h => (ite_eq_left (e:=R.matchingWeight t) hf).trans h)
        · have hm := (mem_union.mp ht).resolve_left hf
          exact Or.inr ((hrows.2.exists_eq hm).imp fun j h => (ite_eq_right (t:=R.foldWeight t) hf).trans h)

      · intro _ _
        obtain ⟨τ,hτ,hM,hw⟩ := (matchedMiddleVarianceArms (hMR:=hMR) (hFour:=hFour) U b i hs).property.2
        change univ.image τ=R.matching at hM
        have hmem (j) : τ j∈R.matching := hM ▸ mem_image_of_mem τ (mem_univ j)
        have hnf (j) : τ j∉R.fold := fun h => disjoint_left.mp R.separate h (hmem j)
        refine ⟨⟨τ,hτ,fun j => mem_union_right _ (hmem j),fun j => (ite_eq_right (hnf j)).trans (hw j),
          fun j => ite_eq_right (hnf j),fun j k e => ?_,fun t ht => ?_⟩⟩
        · exact (pricedMiddleVarianceArms (hMR:=hMR) (hFour:=hFour) U b i hs).property.2
            _ (hmem j) _ (hmem k) e
        · by_cases hf : t∈R.fold
          · have hrows := (matchedMiddleVarianceArms (hMR:=hMR) (hFour:=hFour) U b i hs).property
            obtain ⟨j,hj⟩ := hrows.1.exists_eq hf
            exact Or.inl ⟨j,(ite_eq_left hf).trans hj⟩
          · have hm := (mem_union.mp ht).resolve_left hf
            rw [←hM] at hm
            obtain ⟨j,_,hj⟩ := mem_image.mp hm
            exact Or.inr ⟨j,hj.symm⟩

/-- At a block site the native variance pool also identifies every selected
weight with the old graph law for its true fold or matching orientation. -/
noncomputable def physicalBlockVariancePool (L : ℕ) (b : Blk) :
    let a : ScaleAtom L := .inl (.inr b)
    {P : NativeVariancePool ((CL₀).Δ L a) ((CL₀).D L a) //
      ∀ t∈P.entries,(∃ i,blockSite b=.inl i) ∧
        ((∃ j,P.weight t=oldFoldRow hW b j) ∨ (∃ j,P.weight t=oldMatchingRow hW b j))} :=
  let v := orientedBlockVariancePool (hMR:=hMR) (hFour:=hFour) U L b
  ⟨v.val,v.property.1⟩

/-- Exactly four records on every middle atom, and none on a clique, finite upper block or tail. -/
noncomputable def nativeVariancePool (L : ℕ) (b : ScaleAtom L) : NativeVariancePool ((CL₀).Δ L b) ((CL₀).D L b) := by
  rcases b with (q|b)|j
  · exact NativeVariancePool.empty _ _
  · exact (physicalBlockVariancePool (hMR:=hMR) (hFour:=hFour) U L b).val
  · exact NativeVariancePool.empty _ _

def NativeVarianceWord (L : ℕ) (ω : Choice ((CL₀).T L)) : Prop :=
  ∀ b t e, ω b = some (t,e) → t ∈ (nativeVariancePool (hMR := hMR) (hFour := hFour) U L b).entries

variable {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices) G) d)
local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

theorem nativeVarianceWord_zero {L : ℕ} {ω : Choice ((productionData H).CL.T L)}
    (hw : NativeVarianceWord (hMR := hMR) (hFour := hFour) U L ω) :
    RecordsZeroMarginal D L ω :=
  fun b t e ht => (nativeVariancePool (hMR := hMR) (hFour := hFour) U L b).zero t (hw b t e ht)

/-- The physical comparison cost on an eligible word. Both terms use the same selected
half marginals and the identical outside signed Gram law. -/
noncomputable def nativeVariancePrice (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) : ℝ :=
  monomial ((productionData H).CL.πt L) ω *
    (varDiag D L B ω (envM D L ω) - varJ D L B ω (envM D L ω))

theorem nativeVariancePrice_bound (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (hω : IsSelection ω) (hfour : NativeVarianceWord (hMR := hMR) (hFour := hFour) U L ω) :
    |term ((productionData H).FS.lam L) ((productionData H).CL.ζ L) (Fₗ L B) ω| ≤
      nativeVariancePrice U H L B ω :=
  abs_term_le_envVariance L B ω hω (nativeVarianceWord_zero U H hfour)

/-- The original comparison integral on a chosen family of eligible words is bounded
by the variance charge, including the distinct independent-half subtraction on every word. -/
theorem nativeVariancePrice_sum (L : ℕ) (B : Finset ℤ) (W : Finset (Choice ((productionData H).CL.T L)))
    (hW : ∀ ω ∈ W, IsSelection ω ∧ NativeVarianceWord (hMR := hMR) (hFour := hFour) U L ω) :
    ∑ ω ∈ W, |term ((productionData H).FS.lam L) ((productionData H).CL.ζ L) (Fₗ L B) ω| ≤
      ∑ ω ∈ W,nativeVariancePrice U H L B ω :=
  sum_le_sum fun ω h => nativeVariancePrice_bound U H L B ω (hW ω h).1 (hW ω h).2

/-- One-block contraction for the actual unmodified record law. The independent half-law and
the physical diagonal use the centred spectral coefficient of the chosen fold or matching. -/
theorem nativeVarianceInterpolation (L : ℕ) (b : ScaleAtom L) (t : (productionData H).CL.T L b)
    (ht : t ∈ (nativeVariancePool (hMR := hMR) (hFour := hFour) U L b).entries) :
    let k := (nativeVariancePool (hMR := hMR) (hFour := hFour) U L b).cap t
    ∃ w, RecordLawIs w ((productionData H).CL.D L b t) k ∧ ∀ e,
      reservedCut.Below (signedIntegral w)
        ((1-k) • indepLaw reservedCut (plusMarginal reservedCut w) + k • (productionData H).CL.D L b t e) := by
  intro k
  obtain ⟨w,hw⟩ := (nativeVariancePool (hMR := hMR) (hFour := hFour) U L b).law t ht
  refine ⟨w,hw,fun e => ?_⟩
  obtain ⟨hpos,hm,_,hs,hcn⟩ := hw
  have hd : reservedCut.diagonalLaw (plusMarginal reservedCut w) = (productionData H).CL.D L b t e := by
    rw [hm e]
    exact (eq_diagonalLaw_of_isDiagonalAt reservedCut ((productionData H).CL.D_diag L b t e)).symm
  have hmass : (∑ x,plusMarginal reservedCut w x)=1 := by
    have he : plusMarginal reservedCut w = halfMarginalPlus reservedCut ((productionData H).CL.D L b t e) := hm e
    rw [he]
    calc _ = ((productionData H).CL.D L b t e) (fun _ => 1) := by
           have hh := EnvelopeInputs.sum_halfMarginalPlus_mul reservedCut ((productionData H).CL.D L b t e) (fun _ => (1:ℝ))
           simpa only [mul_one] using hh
         _ = 1 := ((productionData H).CL.D_prob L b t e).2
  rw [←hd]
  exact below_centred_interpolation reservedCut (plusMarginal_nonneg _ hpos) (by rw [hmass]; exact zero_lt_one) hs
    (form_signedIntegral_one_right reservedCut w) hcn

end Sarkozy.RecordInduction.Selected.Repair
