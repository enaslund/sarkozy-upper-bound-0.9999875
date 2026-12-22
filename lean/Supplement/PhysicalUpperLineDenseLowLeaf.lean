module

public import Supplement.PhysicalUpperLineDenseLowFactors
public import Supplement.PhysicalUpperLineDenseLowTree
public import Supplement.PhysicalUpperLineDenseHighForms

/-! Soundness of a priced two-witness leaf. The actual signed rational
coefficients are kept in the kernel, including zeros in the supermask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix
open Sarkozy.Recentering Sarkozy.Cuts

private theorem orders (k : Bool) (V C : Finset I) (dis : ∀ i∈V, i∉C) :
    ∃ o : I → ℕ, Function.Injective o ∧ (∀ i ∈ C, ∀ j,j∉C → o i<o j) ∧
      (∀ i,i∉univ \ (V ∪ C) → ∀ j ∈ univ \ (V ∪ C),o i<o j) ∧
      ∑ i ∈ V,ordT (halfGraph k) o i=edgesIn (halfGraph k) V+edgesBetween (halfGraph k) V C := by
  obtain ⟨o,h,beginning,middle,last,_⟩ := cmp_exists_order (halfGraph k) V C dis (fun _ => 0)
  exact ⟨o,h,beginning,middle,cmp_sum_ordT _ _ _ _ h dis (fun i hi j hj => beginning i hi j (dis j hj)) last⟩

variable {p : ℕ} [Fact p.Prime] {k : Bool}
variable (hn : (injLabellings (ZMod p) (G k)).Nonempty)

theorem leaf_form (hp : 2^47≤p) (w : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (D : Insertion.Coeff) (dd : ∀ i j,|D i j|≤1) (M : Finset Edge) (str : Shape M)
    (loops : ∀ e∈M,e.1≠e.2) (P A : Finset Edge) (hc : IsClassDatum M (P,A))
    (v : Fin 2 → Edge) (hw : IsWitness M P A v) (X Z : Finset I) (hcovers : IsCover M P A v X Z)
    (q : ℕ) (hq : 2^(fee (halfGraph k).E (M\(P∪A)) (witV v) (witW v) X Z +
      2*(if witnessIdx P v=univ then 1 else 0))≤q^2)
    (f g : (I → ZMod p) → ℝ) :
    |kernelForm (halfLaw hn) (halfLaw hn) (fun x y=> ∑ S∈cls M P A,expTerm (fun i j=>(D i j:ℝ)) S x y) f g| ≤
      (21/20*(q:ℝ)/p)*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  let Fr := M\(P∪A)
  let V := witV v
  let W := witW v
  let H := halfGraph k
  let b : ℝ := 1/300000
  let μ := halfLaw hn
  let r := (Real.sqrt (p:ℝ))⁻¹
  have xv : ∀ i∈V,i∉X := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hcovers.fst_not_mem j
  have zw : ∀ i∈W,i∉Z := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hcovers.snd_not_mem j
  obtain ⟨ox,hx,bx,mx,sx⟩ := orders k V X xv
  obtain ⟨oz,hz,bz,mz,sz⟩ := orders k W Z zw
  have ds (e : Edge) : |(D e.1 e.2:ℝ)| ≤ 1 := by exact_mod_cast dd e.1 e.2
  have ex := sk_dense_nonstar_leaf w (by omega : p≠2) h4 H (degree_le k) (chart_nonempty hn)
    (n:=18) (by simp [I]) (ehat:=b) (half_error hp k) (by norm_num [b]) M P A loops hc
    v hw (cmp_component_card_le_two _) X Z hcovers ox oz hx hz bx bz mx mz _ ds f g
  let E := fee H.E Fr V W X Z + 2*(if witnessIdx P v=univ then 1 else 0)
  let F := denseLeafProd H p b 18 4 Fr V W X Z ox oz
  let R := rowsR H p 18 univ
  have eq : recordExp H Fr V W ox oz + 2*twoCycleCount (witnessIdx P v)=E := by
    unfold recordExp
    rw [sx,sz,UpperPrime.CompressedSize.beta_of_diagonal _ (witnessIdx_diag hw.mem)]
    rfl
  let K := fun x y : I→ZMod p => ∑ S∈cls M P A,expTerm (fun i j=>(D i j:ℝ)) S x y
  change |μ.expect (fun x=>f x*μ.expect (fun y=>K x y*g y))| ≤
    r^2*Real.sqrt (2^(recordExp H Fr V W ox oz + 2*twoCycleCount (witnessIdx P v))*F)*R^2/(1-b)^2*
      Real.sqrt (μ.expect (fun x=>f x^2))*Real.sqrt (μ.expect (fun y=>g y^2)) at ex
  rw [eq,Real.sqrt_mul (by positivity : 0≤(2:ℝ)^E),High.sqrt_energy,High.sqrt_energy,←kernelForm_apply] at ex
  have root : Real.sqrt ((2:ℝ)^E) ≤ q :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hq⟩
  have sf := sqrt_factors hp k Fr (shape_sub str (sdiff_subset (t:=P∪A))) V W X Z ox oz
  have R0 := rowsR_univ_ge_one (q:=(p:ℝ)) (n:=18) H (fun i=>(half_error hp k i).trans_lt (by norm_num))
  have fact : Real.sqrt F*R^2/(1-b)^2 ≤ 21/20 := by
    apply (div_le_div_of_nonneg_right (mul_le_mul sf (pow_le_pow_left₀ (zero_le_one.trans R0) (row_ratio hp k) 2)
      (sq_nonneg _) (by positivity)) (sq_nonneg _)).trans
    norm_num [b]
  have rs : r^2=(p:ℝ)⁻¹ := coverRow_r_sq (by exact_mod_cast (Fact.out : p.Prime).pos)
  apply ex.trans
  rw [rs]
  calc _ = ((Real.sqrt ((2:ℝ)^E))*(Real.sqrt F*R^2/(1-b)^2)/p)*nrm μ f*nrm μ g := by ring
       _ ≤ ((q:ℝ)*(21/20)/p)*nrm μ f*nrm μ g := by
         gcongr <;> first | exact root | exact fact | exact nrm_nonneg ..
       _ = _ := by ring

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest
