module

public import Supplement.PhysicalUpperRecordsObserved
public import Supplement.PhysicalUpperStrictTensor
public import Sarkozy.DensityMoments.PrefixEqualityEvents

/-! Read the two emitted halves of each physical upper record before tensoring
over the primes. The resulting prime matrices give exactly the old norm and
both terms in the observed change on arbitrary block tests. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.EmittedTensor

open Finset Matrix Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.FiveType.Blocks Sarkozy.IndexSupport Sarkozy.F7Repair Sarkozy.Structured

abbrev Output (q : ℕ) := reservedCut.Half → ZMod q

variable {t : PType × PType} (φ : pattern t)

def read {q : ℕ} (x : t.1.field.Obj × t.2.field.Obj × Fin 2 → ZMod q) : Output q × Output q :=
  (upHalf (t.1.pat φ.1) (t.2.pat φ.2) (layerOf x 0),
   upHalf (t.1.pat φ.1) (t.2.pat φ.2) (layerOf x 1))

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i, Fact (pr i).Prime] (hn : UpperNonempty pr)

local instance : ∀ i : ι, Fintype (Output (pr i) × Output (pr i)) := fun _ => inferInstance

def test (f : halfTest pr) (x : ∀ i, Output (pr i)) := f (fun v i => x i v)

noncomputable abbrev old (i : ι) := graphLaw (fieldGraph t.1.field t.2.field (Fin 2)) (hn.two _ _ i)

noncomputable def pair (P : ∀ i, FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → ZMod (pr i))) (i : ι) :=
  (P i).map (read φ)

noncomputable def marginal (i : ι) : FiniteLaw (Output (pr i)) :=
  margX (pair φ pr (old (t:=t) pr hn) i)

omit [Fintype ι] [DecidableEq ι] in
theorem pair_marginals (P : ∀ i, FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → ZMod (pr i)))
    (hm : ∀ i k, (P i).map (fun y => layerOf y k) = (old (t:=t) pr hn i).map (fun y => layerOf y k))
    (i : ι) (x : Output (pr i)) :
    (∑ y, Nine.Strict.matrixOf (pair φ pr P i) x y) = (marginal φ pr hn i).weight x ∧
    (∑ y, Nine.Strict.matrixOf (pair φ pr P i) y x) = (marginal φ pr hn i).weight x := by
  apply Nine.Strict.weights_of_marginals
  intro f
  let O := old (t:=t) pr hn i
  let h := fun z => f (upHalf (t.1.pat φ.1) (t.2.pat φ.2) z)
  have e (k : Fin 2) := congrArg (fun μ => FiniteLaw.expect μ h) (hm i k)
  simp only [FiniteLaw.expect_map] at e
  have swap := expect_comp_of_weight O (upLayerSwap _ _)
    (fun y => by simp only [O,graphLaw,mem_injLabellings_comp_iff _ _ (upLayerSwap_automorphism _ _) y])
    (fun y => h (layerOf y 0))
  unfold marginal
  rw [← expect_fst (pair φ pr (old pr hn) i) f]
  simp only [pair,FiniteLaw.expect_map]
  exact ⟨e 0, (e 1).trans swap⟩

private theorem tensor_read (P : ∀ i, FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → ZMod (pr i)))
    (F : (∀ i, Output (pr i) × Output (pr i)) → ℝ) :
    (FiniteLaw.tensor P).expect (fun y => F (fun i => read φ (fun v => y v i))) =
      (blockLaw (pair φ pr P)).expect F := by
  rw [expect_tensor_eq_sum]
  exact (DensityMoments.expect_pi_map P (fun _ => read φ) F).symm

theorem eval_matrix (P : ∀ i, FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → ZMod (pr i)))
    (f g : halfTest pr) :
    (FiniteLaw.tensor P).expect (fun y => pullTest pr φ f (layerOf y 0) * pullTest pr φ g (layerOf y 1)) =
      test pr f ⬝ᵥ (piKron (fun i => Nine.Strict.matrixOf (pair φ pr P i)) *ᵥ test pr g) := by
  rw [← Nine.Strict.block_pair_matrix]
  exact tensor_read φ pr P (fun z => test pr f (fun i => (z i).1) * test pr g (fun i => (z i).2))

theorem old_norm (f : halfTest pr) :
    observedNorm pr hn φ f = √(NormBoundsPaper2.ip (fun i => (marginal φ pr hn i).weight) (test pr f) (test pr f)) := by
  let O := old (t:=t) pr hn
  have eq := half_density_eq _ _ (upper_layersSupported pr hn t.1.field t.2.field) (pullTest pr φ f)
  change (FiniteLaw.tensor O).expect _ = (observedNorm pr hn φ f)^2 at eq
  have left := Nine.Strict.block_left_ip (pair φ pr O) (fun i => (marginal φ pr hn i).weight)
    (fun _ _ => rfl) (test pr f)
  have readOld := tensor_read φ pr O (fun z => test pr f (fun i => (z i).1) * test pr f (fun i => (z i).1))
  exact (Real.sqrt_sq (Real.sqrt_nonneg _ : 0 ≤ observedNorm pr hn φ f)).symm.trans
    (congrArg Real.sqrt ((eq.symm.trans readOld).trans left))

theorem old_symmetric (f g : halfTest pr) :
    let O := fun i => Nine.Strict.matrixOf (pair φ pr (old (t:=t) pr hn) i)
    test pr f ⬝ᵥ (piKron O *ᵥ test pr g) = test pr g ⬝ᵥ (piKron O *ᵥ test pr f) := by
  apply (eval_matrix φ pr (old pr hn) f g).symm.trans
  apply Eq.trans _ (eval_matrix φ pr (old pr hn) g f)
  have h := blockGraphLaw_expect_auto pr _ (hn.two t.1.field t.2.field) (upLayerSwap _ _)
    (upLayerSwap_automorphism _ _) (fun y => pullTest pr φ f (layerOf y 0) * pullTest pr φ g (layerOf y 1))
  exact h.symm.trans (FiniteLaw.expect_congr _ (fun y => mul_comm _ _))

theorem observed_change (P : ∀ i, FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → ZMod (pr i)))
    (supp : LayersSupported (FiniteLaw.tensor P) (recHalf pr hn t)) (f g : halfTest pr) :
    observedForm pr hn φ (FiniteLaw.tensor P) f g =
      test pr f ⬝ᵥ (piKron (fun i => Nine.Strict.matrixOf (pair φ pr P i)) *ᵥ test pr g) -
      test pr f ⬝ᵥ (piKron (fun i => Nine.Strict.matrixOf (pair φ pr (old pr hn) i)) *ᵥ test pr g) := by
  have newEval := (pair_density_eq _ _ supp (pullTest pr φ f) (pullTest pr φ g)).symm
  have oldEval := (pair_density_eq _ _ (upper_layersSupported pr hn t.1.field t.2.field)
    (pullTest pr φ f) (pullTest pr φ g)).symm
  unfold observedForm recChangeForm centredForm
  rw [sub_sub_sub_cancel_right]
  exact congrArg₂ (·-·) (newEval.trans (eval_matrix φ pr P f g)) (oldEval.trans (eval_matrix φ pr (old pr hn) f g))

/-- Both signed changes, on one prime and arbitrary old-marginal centered tests. -/
def SingleChanges
    (P : ∀ i, FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → ZMod (pr i)))
    (price : Bool → ℝ) : Prop :=
  ∀ i skew (u v : Output (pr i) → ℝ),
    (marginal φ pr hn i).expect u = 0 → (marginal φ pr hn i).expect v = 0 →
    |NormBoundsPaper2.chg1 (Nine.Strict.matrixOf (pair φ pr P i))
      (Nine.Strict.matrixOf (pair φ pr (old pr hn) i)) (1/2) (if skew then -(1/2) else 1/2)
      (if skew then 0 else 1) u v| ≤ price skew *
        Recentering.nrm (marginal φ pr hn i) u * Recentering.nrm (marginal φ pr hn i) v

/-- One-prime hypothesis for a product of corrected records. The two radii
control the entire centered operators. Only the singleton sector needs
the sharper symmetric and skew estimates on the emitted halves. -/
structure PrimeBounds
    (P : ∀ i, FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → ZMod (pr i)))
    (price : Bool → ℝ) where
  newRadius : ℝ
  oldRadius : ℝ
  new_range : newRadius ∈ Set.Icc 0 1
  old_range : oldRadius ∈ Set.Icc 0 1
  new_norm : ∀ i, SignedGram.CentredNorm (marginal φ pr hn i).weight
    (Nine.Strict.matrixOf (pair φ pr P i)) newRadius
  old_norm : ∀ i, SignedGram.CentredNorm (marginal φ pr hn i).weight
    (Nine.Strict.matrixOf (pair φ pr (old pr hn) i)) oldRadius
  gate : ∀ skew, newRadius^2 + oldRadius^2 ≤ price skew
  single : SingleChanges φ pr hn P price

/-- Sufficient one-prime tests that use only the old full-operator bound.
The new radius is the sum of the old radius and the two signed prices. -/
structure SignedBounds
    (P : ∀ i, FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → ZMod (pr i)))
    (price : Bool → ℝ) where
  oldRadius : ℝ
  old_nonneg : 0 ≤ oldRadius
  radius_le_one : oldRadius + price false + price true ≤ 1
  gate : ∀ skew, (oldRadius + price false + price true)^2 + oldRadius^2 ≤ price skew
  oldForm : ∀ i (u v : Output (pr i) → ℝ),
    (marginal φ pr hn i).expect u = 0 → (marginal φ pr hn i).expect v = 0 →
    |u ⬝ᵥ (Nine.Strict.matrixOf (pair φ pr (old (t:=t) pr hn) i) *ᵥ v)| ≤ oldRadius *
      Recentering.nrm (marginal φ pr hn i) u * Recentering.nrm (marginal φ pr hn i) v
  single : SingleChanges φ pr hn P price

noncomputable def SignedBounds.toPrimeBounds {P : ∀ i, FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → ZMod (pr i))}
    {price : Bool → ℝ} (G : SignedBounds φ pr hn P price)
    (hm : ∀ i k, (P i).map (fun y => layerOf y k) = (old (t:=t) pr hn i).map (fun y => layerOf y k)) :
    PrimeBounds φ pr hn P price := by
  let r := G.oldRadius + price false + price true
  have positive (s : Bool) : 0 ≤ price s := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (G.gate s)
  have ro : G.oldRadius ≤ r := by dsimp [r]; linarith [positive false,positive true]
  have rn := G.old_nonneg.trans ro
  refine ⟨r, G.oldRadius, ⟨rn,G.radius_le_one⟩, ⟨G.old_nonneg,ro.trans G.radius_le_one⟩, ?_, ?_, G.gate, G.single⟩
  · intro i
    let μ := marginal φ pr hn i
    let N := Nine.Strict.matrixOf (pair φ pr P i)
    let O := Nine.Strict.matrixOf (pair φ pr (old (t:=t) pr hn) i)
    have m := pair_marginals φ pr hn P hm i
    apply NormBoundsPaper2.centredNorm_of_form (C := N) μ.nonneg (fun a b => (pair φ pr P i).nonneg (a,b))
      (fun a => (m a).1) (fun a => (m a).2) rn
    intro u v hu hv
    rw [Nine.Strict.nrm_sum,Nine.Strict.nrm_sum]
    let plus := NormBoundsPaper2.chg1 N O (1/2) (1/2) 1 u v
    let minus := NormBoundsPaper2.chg1 N O (1/2) (-(1/2)) 0 u v
    have eq : u ⬝ᵥ (N *ᵥ v) = (u ⬝ᵥ (O *ᵥ v) + plus) + minus := by
      unfold plus minus NormBoundsPaper2.chg1
      ring
    have h0 := G.oldForm i u v hu hv
    have h1 := G.single i false u v hu hv
    have h2 := G.single i true u v hu hv
    change |plus| ≤ _ at h1
    change |minus| ≤ _ at h2
    change |u ⬝ᵥ (N *ᵥ v)| ≤ _
    rw [eq]
    calc
      _ ≤ (|u ⬝ᵥ (O *ᵥ v)| + |plus|) + |minus| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ ((G.oldRadius * Recentering.nrm μ u * Recentering.nrm μ v) +
        price false * Recentering.nrm μ u * Recentering.nrm μ v) +
        price true * Recentering.nrm μ u * Recentering.nrm μ v := add_le_add (add_le_add h0 h1) h2
      _ = _ := by unfold r; ring
  · intro i
    have m := pair_marginals φ pr hn (old (t:=t) pr hn) (fun _ _ => rfl) i
    apply NormBoundsPaper2.centredNorm_of_form (C := Nine.Strict.matrixOf (pair φ pr (old (t:=t) pr hn) i)) (marginal φ pr hn i).nonneg
      (fun a b => (pair φ pr (old (t:=t) pr hn) i).nonneg (a,b))
      (fun a => (m a).1) (fun a => (m a).2) G.old_nonneg
    intro u v hu hv
    simpa only [Nine.Strict.nrm_sum] using G.oldForm i u v hu hv

/-- The prime estimates and matched full half laws suffice for both signed
forms of the corrected product. Arbitrary tests may use every prime jointly. -/
theorem PrimeBounds.block {P : ∀ i, FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → ZMod (pr i))}
    {price : Bool → ℝ} (G : PrimeBounds φ pr hn P price)
    (hm : ∀ i k, (P i).map (fun y => layerOf y k) = (old (t:=t) pr hn i).map (fun y => layerOf y k))
    (supp : LayersSupported (FiniteLaw.tensor P) (recHalf pr hn t)) (skew : Bool) (f g : halfTest pr) :
    let B := observedForm pr hn φ (FiniteLaw.tensor P)
    |(B f g + (if skew then -B g f else B g f))/2| ≤
      price skew * observedNorm pr hn φ f * observedNorm pr hn φ g := by
  let N := fun i => Nine.Strict.matrixOf (pair φ pr P i)
  let O := fun i => Nine.Strict.matrixOf (pair φ pr (old (t:=t) pr hn) i)
  let m := fun i => (marginal φ pr hn i).weight
  let mN := pair_marginals φ pr hn P hm
  let mO := pair_marginals φ pr hn (old pr hn) (fun _ _ => rfl)
  have hN : SignedGram.IsCoupling m N := ⟨fun i x => (mN i x).1, fun i x => (mN i x).2⟩
  have hO : SignedGram.IsCoupling m O := ⟨fun i x => (mO i x).1, fun i x => (mO i x).2⟩
  let α : ℝ := if skew then -(1/2) else 1/2
  let β : ℝ := if skew then 0 else 1
  have many : (abs (1/2 : ℝ) + abs α) * G.newRadius^2 + abs β * G.oldRadius^2 ≤ price skew := by
    have h := G.gate skew
    cases skew <;> norm_num [α,β] at h ⊢ <;> linarith [sq_nonneg G.oldRadius]
  have single i (u v : Output (pr i) → ℝ) (hu : ∑ x, m i x*u x=0) (hv : ∑ x, m i x*v x=0) :=
    G.single i skew u v hu hv
  simp only [← Nine.Strict.nrm_sum] at single
  have H := NormBoundsPaper2.change_le (m:=m) (fun i => (marginal φ pr hn i).nonneg)
    (fun i => (marginal φ pr hn i).total) hN hO
    (fun i x y => (pair φ pr P i).nonneg (x,y)) (fun i x y => (pair φ pr (old pr hn) i).nonneg (x,y))
    (by cases skew <;> norm_num [α,β] : 1/2+α=β) G.new_range.1 G.new_range.2 G.old_range.1 G.old_range.2
    G.new_norm G.old_norm ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (G.gate skew)) many single
    (fun _ _ => 0) (test pr f) (test pr g)
  dsimp only
  rw [observed_change φ pr hn P supp f g, observed_change φ pr hn P supp g f,
    old_symmetric φ pr hn g f, EmittedTensor.old_norm φ pr hn f, EmittedTensor.old_norm φ pr hn g]
  unfold NormBoundsPaper2.chg at H
  change _ ≤ price skew * √(NormBoundsPaper2.ip m (test pr f) (test pr f)) * √(NormBoundsPaper2.ip m (test pr g) (test pr g))
  convert H using 1
  congr 1
  cases skew <;> simp [N,O,α,β] <;> ring

end Sarkozy.RecordInduction.UpperRepair.EmittedTensor
