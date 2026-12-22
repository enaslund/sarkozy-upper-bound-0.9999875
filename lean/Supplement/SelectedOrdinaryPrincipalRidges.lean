module

public import Supplement.SelectedOrdinaryPrincipalMonomials
public import Supplement.SelectedOrdinaryColumnFixed
public import Supplement.SelectedOrdinaryBaseCharacters
public import Sarkozy.JointRows.PaleyCx
public import Sarkozy.SecondOrder.WeightedStars

/-! The single- and double-leaf diagonal contractions on the honest matching pin support. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.ExtractionK
variable {p : ℕ} [Fact p.Prime]

private theorem skew (h3 : p%4=3) (a v : ZMod p) : chiR p (a-v) = -chiR p (v-a) :=
  (congrArg (chiR p) (neg_sub v a).symm).trans (chiR_neg h3 _)

private theorem corr (h3 : p%4=3) (a v : ZMod p) :
    (FiniteLaw.uniform (ZMod p)).expect (fun t=>chiR p (t-a)*chiR p (t-v))=(if a=v then 1 else 0)-1/(p:ℝ) := by
  have hp : (p:ℝ)≠0 := by exact_mod_cast (Fact.out:p.Prime).ne_zero
  have E := Sarkozy.SecondOrder.sum_chi_mul_chi (by omega : p≠2) a v
  have e (t : ZMod p) : chiR p (t-a)*chiR p (t-v)=chiR p (a-t)*chiR p (v-t) := by
    exact (congrArg₂ (·*·) (skew h3 t a) (skew h3 t v)).trans (neg_mul_neg ..)
  rw [FiniteLaw.expect_uniform,ZMod.card,sum_congr rfl fun t _=>e t]
  change (∑t,((quadraticChar (ZMod p) (a-t):ℤ):ℝ)*((quadraticChar (ZMod p) (v-t):ℤ):ℝ))/(p:ℝ)=_
  rw [E];field_simp

private theorem uniform_zero (h3 : p%4=3) (a : ZMod p) :
    (FiniteLaw.uniform (ZMod p)).expect (fun t=>chiR p (t-a))=0 := by
  rw [FiniteLaw.expect_uniform,ZMod.card]
  have eq (t : ZMod p) : chiR p (t-a)= -chiR p (a-t) := skew h3 t a
  rw [sum_congr rfl fun t _=>eq t,sum_neg_distrib]
  have h:=PaleyGauss.sum_chiR_sub h3 a
  rw [h,neg_zero,zero_div]

theorem centered_expect (ν : FiniteLaw (ZMod p)) (u : ZMod p→ℝ) (a : ZMod p) :
    let μ:=FiniteLaw.uniform (ZMod p)
    μ.expect (fun t=>u t*phi ν t a)= μ.expect (fun t=>u t*chiR p (t-a))-
      ν.expect (fun z=>μ.expect (fun t=>u t*chiR p (t-z))) := by
  intro μ
  unfold phi mchi
  simp only [mul_sub,FiniteLaw.expect_sub,←FiniteLaw.expect_const_mul,expect_swap μ ν]

private theorem delta_expect (ν : FiniteLaw (ZMod p)) (a : ZMod p) :
    ν.expect (fun z=>if a=z then (1:ℝ) else 0)=ν.weight a := by
  unfold FiniteLaw.expect
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]

private theorem chi_centered (h3 : p%4=3) (ν : FiniteLaw (ZMod p)) (a y : ZMod p) :
    (FiniteLaw.uniform (ZMod p)).expect (fun t=>chiR p (t-a)*phi ν t y)=
      (if a=y then 1 else 0)-ν.weight a := by
  rw [centered_expect]
  simp only [corr h3,FiniteLaw.expect_sub,delta_expect,FiniteLaw.expect_const]
  ring

theorem singleton_low (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b x : Flat p}
    (hb : Function.Injective b) (good : x∈S b) (i : I) (U : Finset I) (small : U.card≤1) :
    wOp (Base.sites hp W hb) {i} (mon b U) x=0 := by
  let ν:=Base.sites hp W hb
  obtain ⟨_,out,_⟩:=mem_pinLab_iff.mp good
  have h (a : I) : (ν i).weight (b a)=0 := by
    apply ite_eq_right
    intro m;exact (mem_filter.mp m).2.1 (mem_image_of_mem _ (mem_univ a))
  change (FiniteLaw.uniform (ZMod p)).expect (fun t=>mon b U t*∏k∈({i}:Finset I),phi (ν k) t (x k))=0
  simp only [prod_singleton]
  by_cases nil : U=∅
  · subst U
    simp only [mon,prod_empty,one_mul]
    have Eq := centered_expect (ν i) (fun _=>1) (x i)
    simp only [one_mul,uniform_zero h3,FiniteLaw.expect_const,sub_zero] at Eq
    exact Eq
  · obtain ⟨a,eq⟩:=card_eq_one.mp (Nat.le_antisymm small (card_pos.mpr (nonempty_iff_ne_empty.mpr nil)))
    subst U
    simp only [mon,prod_singleton]
    rw [chi_centered h3,h a,ite_eq_right (fun e : b a=x i=>out i (e ▸ mem_image_of_mem _ (mem_univ a))),sub_zero]

theorem pair_ridge (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b x : Flat p}
    (hb : Function.Injective b) (good : x∈S b) (T : Finset I) (size : T.card=2) :
    |wOp (Base.sites hp W hb) T (mon b ∅) x|≤51/(p:ℝ) := by
  let ν:=Base.sites hp W hb
  let μ:=FiniteLaw.uniform (ZMod p)
  obtain ⟨i,j,ij,e⟩:=card_eq_two.mp size
  subst T
  have inj:Function.Injective x := (mem_pinLab_iff.mp good).1
  let f:=fun a=>μ.expect (fun t=>chiR p (t-a)*phi (ν j) t (x j))
  have eq (a : ZMod p) : f a=(if a=x j then 1 else 0)-(ν j).weight a := chi_centered h3 (ν j) a (x j)
  have rid : wOp ν {i,j} (mon b ∅) x=f (x i)-(ν i).expect f := by
    change μ.expect (fun t=>mon b ∅ t*∏k∈({i,j}:Finset I),phi (ν k) t (x k))=_
    simp only [mon,prod_empty,one_mul,prod_insert (notMem_singleton.mpr ij),prod_singleton]
    have h:=centered_expect (ν i) (fun t=>phi (ν j) t (x j)) (x i)
    simpa only [mul_comm,f] using h
  have swap : (ν i).expect (fun a=>if a=x j then (1:ℝ) else 0)=(ν i).weight (x j) := by
    have eδ (a : ZMod p) : (if a=x j then (1:ℝ) else 0)=(if x j=a then 1 else 0) := by
      by_cases q : a=x j
      · subst a;simp
      · simp only [q,Ne.symm q,ite_false]
    simp only [eδ,delta_expect]
  have mean : |(ν i).expect ((ν j).weight)|≤κ/(p:ℝ) := by
    rw [abs_of_nonneg ((ν i).expect_nonneg ((ν j).nonneg))]
    calc _ ≤ (ν i).expect (fun _=>κ/(p:ℝ)) := (ν i).expect_mono (fun y=>Base.density hp W hb j y)
         _ = _ := (ν i).expect_const _
  change |wOp ν {i,j} (mon b ∅) x|≤_
  rw [rid,show f=(fun a=>(if a=x j then 1 else 0)-(ν j).weight a) from funext eq,FiniteLaw.expect_sub,swap]
  change |((if x i=x j then 1 else 0)-(ν j).weight (x i))-((ν i).weight (x j)-(ν i).expect ((ν j).weight))| ≤ _
  rw [ite_eq_right (fun e=>ij (inj e)),zero_sub]
  have q:=abs_sub (-(ν j).weight (x i)) ((ν i).weight (x j)-(ν i).expect ((ν j).weight))
  have v:=abs_sub ((ν i).weight (x j)) ((ν i).expect ((ν j).weight))
  rw [abs_neg,abs_of_nonneg ((ν j).nonneg _)] at q
  rw [abs_of_nonneg ((ν i).nonneg _)] at v
  have a:=Base.density hp W hb j (x i)
  have z:=Base.density hp W hb i (x j)
  change (ν j).weight (x i)≤κ/(p:ℝ) at a
  change (ν i).weight (x j)≤κ/(p:ℝ) at z
  change |-((ν j).weight (x i))-((ν i).weight (x j)-(ν i).expect (fun y=>(ν j).weight y))|≤_
  apply q.trans
  apply (add_le_add a (v.trans (add_le_add z mean))).trans
  norm_num only [κ,c]
  simp only [div_eq_mul_inv]
  linarith only [inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ)≤p)]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
