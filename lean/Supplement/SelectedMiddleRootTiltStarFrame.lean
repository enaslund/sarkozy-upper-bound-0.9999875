module

public import Supplement.SelectedMiddleRootTiltStarMatrix
public import Sarkozy.PositiveRoots.CoherentFrame

/-! Physical Gram estimate for the six features on a uniform oriented triangle. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Star
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.PositiveRoots
open Sarkozy.SpectralC Sarkozy.SpectralD Passive
open scoped ComplexConjugate symmDiff
variable {p : ℕ} [Fact p.Prime]

private theorem density (hn : (injLabellings (ZMod p) triangle).Nonempty) (hp : 64≤p)
    (w : WeilBound (ZMod p)) (j : Fin 3) (x : T p) (t : ZMod p) (hx : graphWeight triangle hn x≠0) :
    condLaw (graphWeight triangle hn) j x t ≤ 8/(p:ℝ) := by
  let d := nbrCount triangle (univ.erase j) j
  have hd : d≤2 := (by decide +kernel : ∀ j : Fin 3,nbrCount triangle (univ.erase j) j≤2) j
  obtain ⟨hpos,hprice⟩ := CoherentFrame.degree_two_price (q:=(p:ℝ)) (by exact_mod_cast hp) hd
  have h3 : (Fintype.card (Fin 3):ℝ)-1=2 := by norm_num
  have he : (p:ℝ)-softError p d-2^d*5 ≤ (p:ℝ)-softError p d-2^d*((Fintype.card (Fin 3):ℝ)-1) := by
    rw [h3]; nlinarith [show (0:ℝ)≤2^d by positivity]
  exact (graphWeight_condLaw_le w triangle hn j (hpos.trans_le he) x t hx).trans
    ((div_le_div_of_nonneg_left (by positivity) hpos he).trans hprice)

private theorem card_pair (S : ↥pairs) : S.val.card=2 := by
  obtain ⟨i,hi⟩ := pairEquiv.surjective S
  rw [←hi]
  change (pair i).card=2
  exact (by decide +kernel : ∀ i : Fin 3, (pair i).card=2) i

private theorem small (S : Finset (Fin 3)) : S.card≤6 :=
  (card_le_univ S).trans (by decide)

private theorem entry (hp : 4096≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) triangle).Nonempty) (a b : Index) (hab : a≠b)
    (f g : ZMod p → ℂ) (hf : meanC f=0) (hg : meanC g=0) :
    ‖∑ x,(graphWeight triangle hn x:ℂ) * (conj (kerMap (featKer pairs a) f x) * kerMap (featKer pairs b) g x)‖ ≤
      7*rp p*Real.sqrt (l2sq f)*Real.sqrt (l2sq g) := by
  let μ := graphWeight triangle hn
  obtain ⟨h0,h1,hi,hj⟩ := graphWeight_hyps triangle hn
  have hp2 : p≠2 := by omega
  have nn (S : ↥pairs) : S.val.Nonempty := card_pos.mp (by rw [card_pair]; decide)
  have vp (i : Fin 3) (S : ↥pairs) (h h' : ZMod p → ℂ) (hz : meanC h'=0) :
      ‖∑ x, (μ x:ℂ)* (conj (kerMap (featKer pairs (.inl i)) h x)*kerMap (featKer pairs (.inr S)) h' x)‖ ≤
      7*rp p*Real.sqrt (l2sq h)*Real.sqrt (l2sq h') := by
    by_cases hh : i∈S.val
    · exact CoherentFrame.price_mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (feat_vert_star_mem_entry hp2 h3 w μ h0 h1 hi hj pairs i S (card_pair S).ge hh h h' hz)
        (CoherentFrame.vertex_star_mem_price hp (card_pair S).ge (small _))
    · exact CoherentFrame.price_mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (feat_vert_star_out_entry hp2 h3 w μ h0 h1 hi hj pairs i S (nn S) hh h h' hz)
        (CoherentFrame.vertex_star_out_price hp (nn S).card_pos (small _))
  rcases a with i | S <;> rcases b with j | T
  · exact CoherentFrame.price_mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (feat_vert_vert_entry hp2 h3 μ h0 h1 hi hj pairs (fun e => hab (congrArg Sum.inl e)) f g hg)
      (CoherentFrame.vertex_price hp)
  · exact vp i T f g hg
  · rw [Overlap.norm_sum_conj_swap]
    exact (vp j S g f hf).trans_eq (by ring)
  · have ne : S.val≠T.val := fun e => hab (congrArg Sum.inr (Subtype.ext e))
    obtain ⟨j,hj'⟩ := symmDiff_nonempty.mpr ne
    exact CoherentFrame.price_mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (feat_star_star_entry hp2 h3 w μ h0 h1 hi hj pairs S T (nn S) (nn T) ne hj'
        (density hn (by omega) w j) f g hg)
      (CoherentFrame.star_price hp (nn S).card_pos (small _) (nn T).card_pos (small _) (small _) (small _))

theorem synthesis (hp : 4096≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) triangle).Nonempty) (f : Index → ZMod p → ℂ) (hf : ∀ a,meanC (f a)=0) :
    ∑ x,graphWeight triangle hn x*‖∑ a,kerMap (StarMatrix.featKer pairs a) (f a) x‖^2 ≤
      (1+35*rp p)*∑ a,l2sq (f a) := by
  have hc : Fintype.card Index=6 := by decide +kernel
  obtain ⟨h0,h1,hi,hj⟩ := graphWeight_hyps triangle hn
  simp only [StarMatrix.featKer_eq_features]
  apply synthesis_bound (graphWeight triangle hn) (featKer pairs) (fun _ _ => 7*rp p)
    (fun _ _ => mul_nonneg (by norm_num) rp_nonneg) (fun _ _ => rfl) _ _
    (entry hp h3 w hn) f hf
  · intro a
    have e (b : Index) : (if a=b then 0 else 7*rp p)=7*rp p-(if a=b then 7*rp p else 0) := by
      split_ifs <;> ring
    simp only [e,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,hc,nsmul_eq_mul]
    norm_num; linarith
  · exact feat_diag (by omega) h3 _ h0 h1 hi hj pairs
      (fun S hS => card_pos.mp (by rw [card_pair ⟨S,hS⟩]; decide))

theorem symmetric (h3 : p%4=3) (x y : T p) : Masks.leading x y=Masks.leading y x := by
  have neg (i j : Fin 3) : L20Cap.chi (x i-y j)= -L20Cap.chi (y j-x i) := by
    rw [show x i-y j= -(y j-x i) by abel]
    exact L20Cap.chi_neg (JointRows.PaleyGauss.chi_neg_one h3) _
  simp [Masks.leading,Fin.sum_univ_three,neg]
  ring

private theorem center_form (h3 : p%4=3) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    (f g : T p → ℝ) :
    let μ := graphLaw triangle hn
    kernelForm μ μ Masks.leading (center μ f) (center μ g)=
      kernelForm μ μ (fun x y => Masks.leading x y-6*(1/(p:ℝ))) f g := by
  let μ := graphLaw triangle hn
  let c := 6*(1/(p:ℝ))
  let B := kernelForm μ μ Masks.leading
  have hrow (f : T p → ℝ) : B f 1=c*μ.expect f := by
    change kernelForm μ μ Masks.leading f (fun _ => 1)=_
    rw [kernelForm_one_right]
    unfold Recentering.ip
    rw [←FiniteLaw.expect_const_mul]
    apply Peyre.expect_congr_ae
    intro x hx
    have hinj : Function.Injective x := Function.injective_iff_pairwise_ne.mpr
      (fun i j hij => graphWeight_inj triangle hn x i j hx hij)
    change f x*(graphLaw triangle hn).expect (Masks.leading x)=c*f x
    rw [Masks.leading_row h3 hn x hinj,mul_comm]
  have hcol (f : T p → ℝ) : B 1 f=c*μ.expect f := by
    rw [←hrow]
    change (∑ x,∑ y,μ.weight x*μ.weight y*1*Masks.leading x y*f y)=
      ∑ x,∑ y,μ.weight x*μ.weight y*f x*Masks.leading x y*1
    rw [sum_comm]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    rw [symmetric h3 y x]; ring
  have ce (f : T p → ℝ) : center μ f=f-μ.expect f • (1 : T p → ℝ) := by funext x; simp [center]
  dsimp only
  change B (center μ f) (center μ g)=kernelForm μ μ (fun x y => Masks.leading x y-c) f g
  rw [kernelForm_sub_const,ce f, map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,hcol,expect_center,mul_zero,mul_zero,sub_zero,ce g,map_sub,map_smul,smul_eq_mul,hrow]
  ring

/-- The actual twelve monomials, with their constant mode removed, cost
`κ r(1+35r)` by the five off-diagonal entries in each feature Gram row. -/
theorem leading_form (hp : 4096≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) triangle).Nonempty) (f g : T p → ℝ) :
    let μ := graphLaw triangle hn
    |kernelForm μ μ (fun x y => Masks.leading x y-6*(1/(p:ℝ))) f g|≤
      Layer.kappa*(1+35*rp p)*rp p*nrm μ f*nrm μ g := by
  let μ := graphLaw triangle hn
  let lift (f : T p → ℝ) (x : T p) : ℂ := f x
  have h := StarMatrix.starPart_norm_le (by omega) h3 μ.weight μ.nonneg μ.total (graphWeight_inv triangle hn)
    D L R pairs (by unfold Layer.kappa; positivity)
    (show 0≤1+35*rp p by have := rp_nonneg (p:=p); positivity) coefficient_norm (synthesis hp h3 w hn) (lift f) (lift g)
  have c (F : T p → ℝ) (x : T p) : StarMatrix.cent μ.weight (lift F) x=(center μ F x:ℂ) := by
    simp only [StarMatrix.cent,StarMatrix.muE,center,FiniteLaw.expect,lift]; push_cast; rfl
  have be : StarMatrix.bil μ.weight (StarMatrix.cent μ.weight (lift f)) (StarMatrix.starPart D L R pairs)
    (StarMatrix.cent μ.weight (lift g)) =
      (kernelForm μ μ Masks.leading (center μ f) (center μ g):ℂ) := by
    simp only [StarMatrix.bil,c,physical,kernelForm,LinearMap.mk₂_apply,Complex.conj_ofReal]
    push_cast; rfl
  have n (f : T p → ℝ) : Real.sqrt (∑ x, μ.weight x*‖lift f x‖^2)=nrm μ f := by
    simp [nrm,Recentering.ip,FiniteLaw.expect,lift,sq]
  rw [be,Complex.norm_real,Real.norm_eq_abs,center_form h3 hn,n,n] at h
  exact h.trans_eq (by ring)

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Star
