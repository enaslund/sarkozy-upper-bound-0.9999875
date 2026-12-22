module

public import Supplement.PhysicalUpperLineMatchingSelected
public import Supplement.PhysicalUpperLineSwapForms

/-! An alternative input for the eight LR/RL records: on each block,
a single old signed form on involution differences suffices. The
accepting law, both complete marginals and its zero skew cost are proved. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.HsumProof
open Sarkozy.UpperComparison Sarkozy.RecordInduction.UpperRepair Sarkozy.Labellings
open Sarkozy.ComparisonLawPaper Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper

theorem remaining_states : ∀ t,mergeLineRemaining t=true → t=LineSwap.state false ∨ t=LineSwap.state true := by decide +kernel

/-- Transport the specified LR or RL family to any of the remaining states. -/
def onLineStates {B : PType × PType → Sort*} (family : ∀ s, B (LineSwap.state s))
    (t : PType × PType) (ht : mergeLineRemaining t = true) : B t :=
  if eq : t = LineSwap.state false then eq.symm ▸ family false
  else ((remaining_states t ht).resolve_left eq).symm ▸ family true

theorem onLineStates_state {B : PType × PType → Sort*} (family : ∀ s, B (LineSwap.state s))
    (s : Bool) (ht : mergeLineRemaining (LineSwap.state s) = true) :
    onLineStates family (LineSwap.state s) ht = family s := by
  cases s <;> simp [onLineStates, LineSwap.state] <;> rfl

abbrev LineLayers {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i, Fact (pr i).Prime]
    (hn : UpperNonempty pr) (r : ℝ) (cs ca : PType × PType → ℝ) (t : PType × PType) :=
  ∀ φ : pattern t, upperFate (ordinary t φ) = .changed → UpperRepair.Layer pr hn r t φ (cs t) (ca t)

theorem remaining_state_caps : ∀ (k : Fin 310) (s : Bool),
    0≤(UpperPrice.stateCap k (LineSwap.state s)).1 ∧ 0≤(UpperPrice.stateCap k (LineSwap.state s)).2 ∧
    0<(changedOf (LineSwap.state s)).card := by decide +kernel

noncomputable def swapPrice (k : Fin 310) (t : PType×PType) : ℝ :=
  ((UpperPrice.stateCap k t).1:ℝ)/(changedOf t).card

def SwapPrices (w : Target.Weil) (A : LocalInputs) : Prop :=
  ∀ b : UpperPrice.UpperBlock,∀ s : Bool,∀ φ : pattern (LineSwap.state s),
    upperFate (ordinary (LineSwap.state s) φ)=.changed →
    let pr := primes b.2.val
    let hn := upperNe w (upperConfig A b)
    let d := fun f : halfTest pr => LineSwap.difference pr (pullTest pr φ f)
    ∀ f g, |Rename.eval pr (Rename.original pr hn (LineSwap.state s).1.field (LineSwap.state s).2.field) (d f) (d g)| ≤
      2*(swapPrice b.1 (LineSwap.state s)*BlockSpecPaper.blockScale b.2.val*observedNorm pr hn φ f*observedNorm pr hn φ g)

noncomputable def SwapPrices.layer {w A} (H : SwapPrices w A) (b : UpperPrice.UpperBlock) (s : Bool) :
    LineLayers (primes b.2.val) (upperNe w (upperConfig A b)) (BlockSpecPaper.blockScale b.2.val)
      (swapPrice b.1) (fun _ => 0) (LineSwap.state s) := by
  intro φ hc
  let pr := primes b.2.val
  let hn := upperNe w (upperConfig A b)
  refine {toLayerLaw := LineSwap.layer pr hn φ, sym := ?_,skew := ?_}
  · intro f g
    rw [←LineSwap.observed_symmetric pr hn φ f g]
    rw [show ∀ z : ℝ,(z+z)/2=z by intro z;ring,LineSwap.observed_difference,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_iff₀ (by norm_num)).mpr ((H b s φ hc f g).trans_eq (mul_comm 2 _))
  · intro f g
    rw [←LineSwap.observed_symmetric pr hn φ f g,sub_self]
    simp

noncomputable def SwapPrices.toRemaining {w A} (H : SwapPrices w A) : MergeLineRecords w A where
  cs b j := swapPrice b.1 j.2.1
  ca _ _ := 0
  cs_nonneg b j ht := by
    obtain ⟨s,hs⟩ : ∃ s,j.2.1=LineSwap.state s := (remaining_states _ ht).elim (fun h=>⟨false,h⟩) (fun h=>⟨true,h⟩)
    rw [hs]
    exact div_nonneg (by exact_mod_cast (remaining_state_caps b.1 s).1) (Nat.cast_nonneg _)
  ca_nonneg _ _ _ := le_rfl
  layer b t ht := onLineStates
    (B := LineLayers _ (upperNe w (upperConfig A b)) (BlockSpecPaper.blockScale b.2.val) (swapPrice b.1) (fun _ => 0))
    (H.layer b) t ht
  ledger b t ht := by
    obtain ⟨s,rfl⟩ : ∃ s,t=LineSwap.state s := (remaining_states _ ht).elim (fun h=>⟨false,h⟩) (fun h=>⟨true,h⟩)
    let t := LineSwap.state s
    have h := remaining_state_caps b.1 s
    have eq : (∑ j∈changedOf t,swapPrice b.1 j.2.1)=∑ _∈changedOf t,swapPrice b.1 t :=
      sum_congr rfl fun _ hj=>congrArg (swapPrice b.1) (mem_filter.mp hj).2.2
    change (∑ j∈changedOf t,_)≤_ ∧ (∑ _∈changedOf t,(0:ℝ))≤_
    rw [eq,sum_const,nsmul_eq_mul,sum_const_zero]
    refine ⟨?_,by exact_mod_cast h.2.1⟩
    have hp : (0:ℝ)<(changedOf t).card := Nat.cast_pos.mpr h.2.2
    exact le_of_eq (by unfold swapPrice;field_simp;rfl)

/-- Instantiating the swap record returns exactly the proved swap law. -/
theorem SwapPrices.toRemaining_law {w A} (H : SwapPrices w A) (b : UpperPrice.UpperBlock) (s : Bool)
    (ht : mergeLineRemaining (LineSwap.state s) = true) (φ : pattern (LineSwap.state s))
    (hc : upperFate (ordinary _ φ) = .changed) :
    (H.toRemaining.layer b _ ht φ hc).law = (LineSwap.layer _ (upperNe w (upperConfig A b)) φ).law := by
  change ((onLineStates (B := LineLayers _ _ _ (swapPrice b.1) (fun _ => 0)) (H.layer b) _ ht) φ hc).law = _
  rw [onLineStates_state]
  rfl

end Sarkozy.RecordInduction.Selected.Repair
