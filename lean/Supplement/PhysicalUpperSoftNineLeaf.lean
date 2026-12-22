module

public import Supplement.PhysicalUpperSoftNineLeafFactors
public import Sarkozy.PositiveRoots.Chamber
public import Supplement.PhysicalUpperSoftNineTree

/-! Soundness of one weighted two-witness leaf. The mandatory coefficients
factor out before extraction, while every optional coefficient retains its
actual signed value in the polynomial. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix
open Sarkozy.Recentering Sarkozy.Cuts
open scoped BigOperators

private noncomputable def stripped (D : Coeff) (P : Finset Edge) (e : Edge) : ℝ := if e∈P then 1 else D e.1 e.2

private theorem strip_term {p : ℕ} [Fact p.Prime] (D : Coeff) (P S : Finset Edge) (hs : P⊆S) (x y : I → ZMod p) :
    expTerm (fun i j => (D i j:ℝ)) S x y = (weight D P:ℝ) * ∏ e ∈ S,stripped D P e*chiRe (y e.2-x e.1) := by
  let fixed := fun e : Edge => if e∈P then (D e.1 e.2:ℝ) else 1
  have mult (e : Edge) : (D e.1 e.2:ℝ)*chiRe (y e.2-x e.1) =
      fixed e*(stripped D P e*chiRe (y e.2-x e.1)) := by
    by_cases h : e∈P <;> simp [fixed,stripped,h]
  have pre : ∏ e ∈ S,fixed e=∏ e ∈ P,fixed e := (prod_subset hs fun e _ hn => by simp [fixed,hn]).symm
  unfold expTerm
  simp only [mult,prod_mul_distrib,pre]
  congr 1
  simp only [weight,Rat.cast_prod]
  exact prod_congr rfl fun e he => by simp [fixed,he]

private theorem complement_cover (M P A : Finset Edge) (w : Fin 2 → Edge) :
    IsCover M P A w (univ \ witV w) (univ \ witW w) := by
  have hx : univ.filter (fun j => ∀ i,(w i).1 ≠ j)=univ \ witV w := by ext; simp [witV]
  have hy : univ.filter (fun j => ∀ i,(w i).2 ≠ j)=univ \ witW w := by ext; simp [witW]
  simpa only [←hx,←hy] using isCover_compl M P A w

private theorem witness_orders (k : Fin 3) (V : Finset I) :
    ∃ o : I → ℕ, Function.Injective o ∧ (∀ i ∈ univ \ V, ∀ j,j∉univ \ V → o i<o j) ∧
      (∀ i,i∉univ \ (V ∪ (univ \ V)) → ∀ j ∈ univ \ (V ∪ (univ \ V)),o i<o j) ∧
      ∑ i ∈ V,ordT (halfGraph k) o i=edgesIn (halfGraph k) V+edgesBetween (halfGraph k) V (univ \ V) := by
  have dis (i : I) (hi : i∈V) : i∉univ \ V := by simp [hi]
  obtain ⟨o,h,beginning,middle,last,_⟩ := cmp_exists_order (halfGraph k) V (univ \ V) dis (fun _ => 0)
  exact ⟨o,h,beginning,middle,cmp_sum_ordT _ _ _ _ h dis (fun i hi j hj => beginning i hi j (dis j hj)) last⟩

variable {p : ℕ} [Fact p.Prime] {k : Fin 3}
variable (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)

theorem leaf_form (hp : 2^47≤p) (w : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (D : Coeff) {a : ℕ} (geo : collGeometry k D a) (loops : ∀ i,D i i=0)
    (P A : Finset Edge) (hc : IsClassDatum (occupied D) (P,A)) (v : Fin 2 → Edge) (hw : IsWitness (occupied D) P A v)
    (q : ℕ) (hq : 10000*(weight D P)^2*(2:ℚ)^(exposure k (occupied D) P A v)≤(q:ℚ)^2)
    (f g : (I → ZMod p) → ℝ) :
    |kernelForm (halfLaw hn) (halfLaw hn)
      (fun x y => ∑ S ∈ cls (occupied D) P A,expTerm (fun i j => (D i j:ℝ)) S x y) f g| ≤
      (101/100*(q:ℝ)/100/p)*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  let M := occupied D
  let V := witV v
  let W := witW v
  let Fr := M \ (P∪A)
  let G₀ := halfGraph k
  let μ := halfLaw hn
  let b : ℝ := 1/1000000
  let r := (Real.sqrt (p:ℝ))⁻¹
  obtain ⟨ox,hx,bx,mx,sx⟩ := witness_orders k V
  obtain ⟨oz,hz,bz,mz,sz⟩ := witness_orders k W
  have lo (e : Edge) (he : e∈M) : e.1≠e.2 := by
    intro h
    exact (mem_filter.mp he).2 (by rw [h,loops])
  have ds (e : Edge) : |stripped D P e|≤1 := by
    by_cases he : e∈P
    · simp [stripped,he]
    · simp only [stripped,he,ite_false]
      exact_mod_cast geo.1 e.1 e.2
  let kern := fun x y : I → ZMod p => ∑ S ∈ cls M P A,∏ e ∈ S,stripped D P e*chiRe (y e.2-x e.1)
  have ex := sk_dense_nonstar_leaf w (by omega : p≠2) h4 G₀ (degree_le k) (chart_nonempty hn)
    (n:=9) (by simp [I]) (ehat:=b) (half_error hp k) (by norm_num [b]) M P A lo hc
    v hw (cmp_component_card_le_two _) _ _ (complement_cover M P A v) ox oz hx hz bx bz mx mz _ ds f g
  let E := exposure k M P A v
  let F := denseLeafProd G₀ p b 9 3 Fr V W (univ \ V) (univ \ W) ox oz
  let R := rowsR G₀ p 9 univ
  have equal : recordExp G₀ Fr V W ox oz + 2*twoCycleCount (witnessIdx P v)= E := by
    unfold recordExp
    rw [sx,sz,UpperPrime.CompressedSize.beta_of_diagonal _ (witnessIdx_diag hw.mem)]
    rfl
  change |μ.expect (fun x => f x*μ.expect (fun y => kern x y*g y))| ≤
    r^2*Real.sqrt (2^(recordExp G₀ Fr V W ox oz + 2*twoCycleCount (witnessIdx P v))*F)*R^2/(1-b)^2*
      Real.sqrt (μ.expect (fun x => f x^2))*Real.sqrt (μ.expect (fun y => g y^2)) at ex
  rw [equal,Real.sqrt_mul (by positivity : 0≤(2:ℝ)^E)] at ex
  have sr (s : (I → ZMod p) → ℝ) : Real.sqrt (μ.expect (fun x => s x^2))=nrm μ s := by simp [nrm,Recentering.ip,pow_two]
  rw [sr,sr,←kernelForm_apply] at ex
  have rs : r^2=(p:ℝ)⁻¹ := coverRow_r_sq (by exact_mod_cast (Fact.out : p.Prime).pos)
  have sf : Real.sqrt F≤(1001/1000:ℝ)^9 := square_root_factors hp k D geo Fr sdiff_subset V W ox oz
  have R0 : 0≤R := (zero_le_one.trans (rowsR_univ_ge_one (q:=(p:ℝ)) (n:=9) G₀ (fun i => (half_error hp k i).trans_lt (by norm_num))))
  have fact : Real.sqrt F*R^2/(1-b)^2 ≤ 101/100 := by
    apply (div_le_div_of_nonneg_right (mul_le_mul sf (pow_le_pow_left₀ R0 (row_ratio hp k) 2) (sq_nonneg _) (by positivity)) (sq_nonneg (1-b))).trans
    norm_num [b]
  have root : |(weight D P:ℝ)| * Real.sqrt ((2:ℝ)^E) ≤ (q:ℝ)/100 := by
    have pr : 10000*(weight D P:ℝ)^2*(2:ℝ)^E ≤ (q:ℝ)^2 := by exact_mod_cast hq
    have he : 0≤(2:ℝ)^E := by positivity
    apply (abs_le_of_sq_le_sq' (b:=(q:ℝ)/100) ?_ (by positivity)).2
    rw [mul_pow,sq_abs,Real.sq_sqrt he]
    linarith
  have raw : (fun x y : I → ZMod p => ∑ S ∈ cls M P A,expTerm (fun i j => (D i j:ℝ)) S x y) =
      fun x y => (weight D P:ℝ)*kern x y := by
    funext x y
    rw [show (weight D P:ℝ)*kern x y = ∑ S ∈ cls M P A,(weight D P:ℝ)*(∏ e ∈ S,stripped D P e*chiRe (y e.2-x e.1)) from mul_sum ..]
    exact sum_congr rfl fun S hs => strip_term D P S (mem_cls.mp hs).1 x y
  change |kernelForm μ μ _ f g|≤_
  rw [raw,PositiveRoots.kernelForm_smul,abs_mul]
  apply (mul_le_mul_of_nonneg_left ex (abs_nonneg _)).trans
  rw [rs]
  calc _ = ((|(weight D P:ℝ)| * Real.sqrt ((2:ℝ)^E))*(Real.sqrt F*R^2/(1-b)^2)/p)*nrm μ f*nrm μ g := by ring
       _ ≤ (((q:ℝ)/100)*(101/100)/p)*nrm μ f*nrm μ g := by
         gcongr <;> exact nrm_nonneg ..
       _ = _ := by ring

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped
