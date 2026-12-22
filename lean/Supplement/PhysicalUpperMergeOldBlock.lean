module

public import Supplement.PhysicalUpperMergeCovariance
public import Supplement.PhysicalUpperMergeTransport
public import Supplement.PhysicalUpperSoftNineField

/-! The complete centered covariance of the original fold/matching block is
at most 5 times its largest prime scale, on every field test. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Rename
open Finset Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.Recentering Sarkozy.Cuts
open Sarkozy.Extraction Sarkozy.FiveType.Blocks Nine.Soft Nine.Soft.Stars.Insertion

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
variable (hne : UpperNonempty pr) {k : Fin 3}
local notation "oneH" => UpperNonempty.one hne (PType.field (Prod.fst (st k))) (PType.field (Prod.snd (st k)))
local notation "twoH" => UpperNonempty.two hne (PType.field (Prod.fst (st k))) (PType.field (Prod.snd (st k)))
local notation "m" => fun i => oldMarginal (twoH i)
local notation "O" => fun i => originalPair (twoH i)

noncomputable abbrev mean {a b : FType} (f : test pr a b) :=
  (original pr hne a b).expect (fun y => f (layerOf y 0))

theorem old_eval_block (f g : test pr (st k).1.field (st k).2.field) :
    eval pr (original pr hne _ _) f g=blockForm O (blockTest pr f) (blockTest pr g) := by
  change (recOld pr hne (st k)).expect _=_
  rw [original_field_law pr hne,FiniteLaw.expect_map]
  rfl

theorem old_mean_block (f : test pr (st k).1.field (st k).2.field) :
    mean pr hne f=(blockLaw m).expect (blockTest pr f) := by
  have eq := old_eval_block pr hne f (fun _ => 1)
  simpa only [eval,mul_one] using eq.trans (left_marginal O m (fun i x => original_marginals (twoH i) x) (blockTest pr f))

theorem old_norm_block (f : test pr (st k).1.field (st k).2.field) :
    norm pr hne f=Recentering.nrm (blockLaw m) (blockTest pr f) := by
  exact congrArg Real.sqrt (old_mean_block pr hne (fun z => f z*f z))

theorem original_covariance (hp : ∀ i,2^47≤pr i) (h3 : ∀ i,pr i%4=3) (w : Target.Weil)
    (h4 : ∀ i,FourCycleBound (pr i)) (φ : Nine.Pat (st k)) (hc : upperFate (ordinary (st k) φ)=.changed)
    (r : ℝ) (r0 : 0≤r) (hr : ∀ i,(√(pr i:ℝ))⁻¹≤r) (small : r≤1/1000)
    (f g : test pr (st k).1.field (st k).2.field) :
    |eval pr (original pr hne _ _) f g-mean pr hne f*mean pr hne g|≤5*r*norm pr hne f*norm pr hne g := by
  rw [old_eval_block pr hne,old_mean_block pr hne,old_mean_block pr hne,old_norm_block pr hne,old_norm_block pr hne]
  apply tensor_covariance O m (fun i x => original_marginals (twoH i) x) (by positivity) (by linarith)
  intro i u v hu hv
  have b := (prime_norms (hp i) (h3 i) w (h4 i) (oneH i) (twoH i) φ hc
    (chosen (hp i) (h3 i) w (h4 i) (oneH i) (twoH i) φ hc) u v hu hv).1
  exact b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr i) (by norm_num))
    (Cuts.nrm_nonneg _ _)) (Cuts.nrm_nonneg _ _))

end Sarkozy.RecordInduction.UpperRepair.Rename
