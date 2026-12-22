module

public import Supplement.PhysicalUpperLineDenseSelected
public import Supplement.PhysicalUpperEmittedTensor

/-! The remaining signed LR and RL prices can be checked on the individual
prime couplings. The product estimates retain the full emitted tests and use
the same band mixture for both signs. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords

open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.HsumProof
open Sarkozy.UpperComparison Sarkozy.RecordInduction.UpperRepair Sarkozy.Labellings
open Sarkozy.ComparisonLawPaper Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper

variable {w : Target.Weil} {A : LocalInputs}

noncomputable def componentPrime (b : UpperPrice.UpperBlock) (v : Fin 3)
    (data : ∀ a, rawEstimates w A b v a) (φ : pattern (LineSwap.state (DenseMerge.isRL v)))
    (changed : upperFate (ordinary _ φ) = .changed) (i) :=
  let hn := upperNe w (upperConfig A b)
  (DenseMerge.densePrimeLayer v (prime_ge_P3 b i) (blockPrimes_mod_ge _ i).1 (primeWeil w b i)
    (hn.one _ _ i) (hn.two _ _ i) (fun a => data a i) φ changed).law

private theorem componentBlock_tensor (b : UpperPrice.UpperBlock) (v : Fin 3)
    (data : ∀ a, rawEstimates w A b v a) (φ : pattern (LineSwap.state (DenseMerge.isRL v)))
    (hc : upperFate (ordinary _ φ) = .changed) :
    (componentBlock w A b v data φ hc).law = FiniteLaw.tensor (componentPrime (w:=w) (A:=A) b v data φ hc) :=
  DenseMerge.denseBlockLaw _ (upperNe w (upperConfig A b)) v (prime_ge_P3 b)
    (fun i => (blockPrimes_mod_ge _ i).1) (primeWeil w b) (fun i a => data a i) φ hc

private theorem componentPrime_marginals (b : UpperPrice.UpperBlock) (v : Fin 3)
    (data : ∀ a, rawEstimates w A b v a) (φ : pattern (LineSwap.state (DenseMerge.isRL v)))
    (hc : upperFate (ordinary _ φ) = .changed) (i) (k : Fin 2) :
    ((componentPrime (w:=w) (A:=A) b v data φ hc i).map (fun y => layerOf y k)) =
      (EmittedTensor.old (t:=LineSwap.state (DenseMerge.isRL v)) (primes b.2.val)
        (upperNe w (upperConfig A b)) i).map (fun y => layerOf y k) :=
  DenseMerge.densePrimeLayer_marginals v (prime_ge_P3 b i) (blockPrimes_mod_ge _ i).1 (primeWeil w b i)
    ((upperNe w (upperConfig A b)).one _ _ i) ((upperNe w (upperConfig A b)).two _ _ i)
    (fun a => data a i) φ hc k

noncomputable def primeLaw (D : Corrections w A) (b : UpperPrice.UpperBlock) :
    (s : Bool) → (φ : pattern (LineSwap.state s)) → upperFate (ordinary _ φ) = .changed →
      ∀ i, FiniteLaw (DenseMerge.FullSites s → ZMod (primes b.2.val i))
  | false, φ, hc => if b.1.val < 301 then componentPrime (w:=w) (A:=A) b 1 (D.le b) φ hc else componentPrime (w:=w) (A:=A) b 0 (D.le b) φ hc
  | true, φ, hc => componentPrime (w:=w) (A:=A) b 2 (fun _ => D.el b) φ hc

theorem law_tensor (D : Corrections w A) (b : UpperPrice.UpperBlock) (s : Bool) (φ : pattern (LineSwap.state s))
    (hc : upperFate (ordinary _ φ) = .changed) :
    (law D b s φ hc).law = FiniteLaw.tensor (primeLaw D b s φ hc) := by
  cases s
  · by_cases h : b.1.val < 301
    · have eq : primeLaw D b false φ hc = componentPrime (w:=w) (A:=A) b 1 (D.le b) φ hc := ite_eq_left h
      have el : law D b false φ hc = componentBlock w A b 1 (D.le b) φ hc := ite_eq_left h
      rw [eq,el]
      exact componentBlock_tensor (w:=w) (A:=A) b 1 (D.le b) φ hc
    · have eq : primeLaw D b false φ hc = componentPrime (w:=w) (A:=A) b 0 (D.le b) φ hc := ite_eq_right h
      have el : law D b false φ hc = componentBlock w A b 0 (D.le b) φ hc := ite_eq_right h
      rw [eq,el]
      exact componentBlock_tensor (w:=w) (A:=A) b 0 (D.le b) φ hc
  · exact componentBlock_tensor (w:=w) (A:=A) b 2 (fun _ => D.el b) φ hc

theorem primeLaw_marginals (D : Corrections w A) (b : UpperPrice.UpperBlock) (s : Bool)
    (φ : pattern (LineSwap.state s)) (hc : upperFate (ordinary _ φ) = .changed) (i) (k : Fin 2) :
    ((primeLaw D b s φ hc i).map (fun y => layerOf y k)) =
      (EmittedTensor.old (t:=LineSwap.state s) (primes b.2.val) (upperNe w (upperConfig A b)) i).map
        (fun y => layerOf y k) := by
  cases s
  · by_cases h : b.1.val < 301
    · have eq : primeLaw D b false φ hc = componentPrime (w:=w) (A:=A) b 1 (D.le b) φ hc := ite_eq_left h
      rw [eq]
      exact componentPrime_marginals (w:=w) (A:=A) b 1 (D.le b) φ hc i k
    · have eq : primeLaw D b false φ hc = componentPrime (w:=w) (A:=A) b 0 (D.le b) φ hc := ite_eq_right h
      rw [eq]
      exact componentPrime_marginals (w:=w) (A:=A) b 0 (D.le b) φ hc i k
  · exact componentPrime_marginals (w:=w) (A:=A) b 2 (fun _ => D.el b) φ hc i k

/-- Both radii, the two one-prime form comparisons and the scalar squared-radius
gate for the actual mixture at the selected band. Each price includes its block scale. -/
def PrimePrices (D : Corrections w A) : Prop :=
  ∀ b s φ, ∀ hc : upperFate (ordinary (LineSwap.state s) φ) = .changed,
    Nonempty (EmittedTensor.PrimeBounds φ (primes b.2.val) (upperNe w (upperConfig A b)) (primeLaw D b s φ hc)
      (fun skew => perRecord b.1 (LineSwap.state s) skew * BlockSpecPaper.blockScale b.2.val))

/-- Test the old centered form and the signed one-prime changes at each
band. The corrected full operator's radius then follows by addition. -/
def SignedPrimePrices (D : Corrections w A) : Prop :=
  ∀ b s φ, ∀ hc : upperFate (ordinary (LineSwap.state s) φ) = .changed,
    Nonempty (EmittedTensor.SignedBounds φ (primes b.2.val) (upperNe w (upperConfig A b)) (primeLaw D b s φ hc)
      (fun skew => perRecord b.1 (LineSwap.state s) skew * BlockSpecPaper.blockScale b.2.val))

theorem SignedPrimePrices.prime {D : Corrections w A} (G : SignedPrimePrices D) : PrimePrices D := by
  intro b s φ hc
  obtain ⟨g⟩ := G b s φ hc
  exact ⟨g.toPrimeBounds _ _ _ (primeLaw_marginals D b s φ hc)⟩

theorem PrimePrices.block {D : Corrections w A} (G : PrimePrices D) : Prices D := by
  intro b s φ hc
  dsimp only
  intro f g
  obtain ⟨bounds⟩ := G b s φ hc
  have h := law_tensor D b s φ hc
  have supp := (law D b s φ hc).support
  rw [h] at supp
  have eq := bounds.block _ _ _ (primeLaw_marginals D b s φ hc) supp
  have plus := eq false f g
  have minus := eq true f g
  rw [h]
  refine ⟨plus, ?_⟩
  change |(_ + (-_))/2| ≤ _ at minus
  simpa only [sub_eq_add_neg] using minus

end Sarkozy.RecordInduction.Selected.Repair.DenseRecords
