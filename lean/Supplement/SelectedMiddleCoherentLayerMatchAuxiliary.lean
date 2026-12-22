module

public import Supplement.SelectedMiddleCoherentLayerMatchCube

/-! Treat the auxiliary trace label as one extra uniform input coordinate.
The unpaired trace factors on the input side are contractions on that
extended cube. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap
open Sarkozy.SpectralC.TwoLabel (fieldLaw)

variable {p k : ℕ} [Fact p.Prime]
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

noncomputable def rawFeature (L : I→Bool) (x : I→ZMod p) (t : ZMod p) : ℝ :=
  ∏ i, if L i then chi (t-x i) else 1

omit [DecidableEq I] in
theorem rawFeature_abs (L : I→Bool) (x : I→ZMod p) (t : ZMod p) : |rawFeature L x t|≤1 := by
  unfold rawFeature
  rw [abs_prod]
  apply prod_le_one₀ (fun _ _=>abs_nonneg _)
  intro i _
  split
  · exact abs_chi_le_one _
  · norm_num

noncomputable def traced (E : I→J→Bool) (L : I→Bool) (R : J→Bool) (x : I→ZMod p) (y : J→ZMod p) : ℝ :=
  graph E x y * ip (fieldLaw p) (rawFeature L x) (rawFeature R y)

def extend (E : I→J→Bool) (L : I→Bool) : I→Option J→Bool := fun i j=>j.elim (L i) (E i)

def attach {Y : Type*} : ((J→Y) × Y) ≃ (Option J→Y) where
  toFun w a := a.elim w.2 w.1
  invFun z := (fun j=>z (some j),z none)
  left_inv _ := rfl
  right_inv _ := by funext i;cases i <;> rfl

omit [Fintype J] [DecidableEq J] in
theorem attach_some {Y : Type*} (y : J→Y) (t : Y) (j : J) : attach (y,t) (some j)=y j := rfl
omit [Fintype J] [DecidableEq J] in
theorem attach_none {Y : Type*} (y : J→Y) (t : Y) : attach (y,t) none=t := rfl

omit [DecidableEq I] [DecidableEq J] in
theorem extended_graph (E : I→J→Bool) (L : I→Bool) (x : I→ZMod p) (y : J→ZMod p) (t : ZMod p) :
    graph (extend E L) x (attach (y,t)) = rawFeature L x t*graph E x y := by
  simp only [graph,Fintype.prod_option,extend,attach_none,attach_some,Option.elim_none,Option.elim_some,
    prod_mul_distrib,rawFeature]
  rfl

theorem attached_expect (f : (Option J→ZMod p)→ℝ) :
    (cube p (Option J)).expect f = (cube p J).expect (fun y=>(fieldLaw p).expect (fun t=>f (attach (y,t)))) := by
  rw [←uniform_reindex attach f]
  change (FiniteLaw.uniform (_×_)).expect _=_
  rw [←FiniteLaw.uniform_product,FiniteLaw.expect_product]
  rfl

theorem augmented_bound (hp : p≠2) (E : I→J→Bool) (L : I→Bool) (R : J→Bool)
    (l : Fin k ↪ I) (r : Fin k ↪ Option J)
    (hd : ∀ a,extend E L (l a) (r a)=true) (ht : ∀ a b,extend E L (l a) (r b)=true → a≤b) :
    Bound (cube p I) (cube p J) (traced E L R) ((Real.sqrt p)⁻¹^k) := by
  intro f g
  let G := fun (z : Option J→ZMod p)=>rawFeature R (fun j=>z (some j)) (z none)*g (fun j=>z (some j))
  have eq : kernelForm (cube p I) (cube p (Option J)) (graph (extend E L)) f G =
      kernelForm (cube p I) (cube p J) (traced E L R) f g := by
    simp only [kernelForm_apply]
    apply (cube p I).expect_congr;intro x
    congr 1
    rw [attached_expect]
    apply (cube p J).expect_congr;intro y
    rw [traced,ip,←FiniteLaw.expect_const_mul,←FiniteLaw.expect_mul_const]
    apply (fieldLaw p).expect_congr;intro t
    rw [extended_graph]
    change rawFeature L x t*graph E x y*(rawFeature R y t*g y)=_
    ring
  have ng : nrm (cube p (Option J)) G ≤ nrm (cube p J) g := by
    let g' := fun (z : Option J→ZMod p)=>g (fun j=>z (some j))
    have n : nrm (cube p (Option J)) g'=nrm (cube p J) g := by
      unfold nrm ip;rw [attached_expect]
      simp only [g',attach_some,FiniteLaw.expect_const]
    rw [←n]
    simpa only [one_mul] using nrm_mul_le (cube p (Option J)) _ g' zero_le_one (fun z => rawFeature_abs R (fun j=>z (some j)) (z none))
  rw [←eq]
  exact (cube_matching hp (extend E L) l r hd ht f G).trans
    (mul_le_mul_of_nonneg_left ng (mul_nonneg (by positivity) (nrm_nonneg _ _)))

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
