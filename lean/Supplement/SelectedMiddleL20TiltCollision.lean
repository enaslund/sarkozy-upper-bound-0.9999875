module

public import Supplement.SelectedMiddleL20TiltSpikes
public import Supplement.SelectedMiddleL20Nonstar
public import Sarkozy.UpperReference.UpperStars

/-! The deleted collisions in the chamber score kernels, with the two
orientations of an equal unordered pair charged to their weighted spike mass. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Recentering Sarkozy.Extraction
open Sarkozy.PositiveRoots.CoherentFrame
open Protected.PrivatePin (fullLaw)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem balanced_row (h3 : p%4=3) (hp : 64≤p) (w : WeilBound (ZMod p)) (h6 : 6≤Fintype.card (ZMod p))
    (x : Full p) (hx : Avoid x) : (halfLaw h6).expect (collK x) ≤ collisionPrice p := by
  let hn := injLabellings_G6_nonempty h6
  have h := balanced_collision_row w (JointRows.PaleyGauss.chi_neg_one h3)
    (by rwa [ZMod.card] : 64≤Fintype.card (ZMod p)) hn (labels x) ((labels_mem x).mpr hx)
  rw [graphLaw_eq_halfLaw h6 hn,ZMod.card] at h
  apply le_trans _ h
  apply le_of_eq
  apply FiniteLaw.expect_congr
  intro y
  rw [collK_eq (JointRows.PaleyGauss.chi_neg_one h3),collisionKernelColl_eq]

theorem conditioned_spike (j : Fin 3) (x : Full p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h6 : 6≤Fintype.card (ZMod p)) :
    (halfLaw h6).expect (fun y => if spike j x y then Ksoft x y else 0) ≤ spikePrice p/prob (fullLaw p) Avoid := by
  unfold halfLaw
  rw [condLaw_expect,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hP_pos h6).le)
  apply le_trans _ (spike_row j x h3 w)
  apply FiniteLaw.expect_mono
  intro y
  by_cases hs : spike j x y <;> by_cases hy : Avoid y <;> simp [hs,hy,Ksoft_nonneg_actual h3]

noncomputable def deletionPrice (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]
    (a b : ℝ) := a*collisionPrice p+b*(spikePrice p / prob (fullLaw p) Avoid)

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
private theorem magnitude (j : Fin 3) (x y : Full p) (h3 : p%4=3) (W : ℝ→ℝ) {a b : ℝ}
    (ho : ¬spike j x y → |W (score j x y)|≤a) (hs : spike j x y → |W (score j x y)|≤a+b) :
    |collK x y * W (score j x y)| ≤ a*collK x y+b*(if spike j x y then Ksoft x y else 0) := by
  have hc := collK_nonneg (JointRows.PaleyGauss.chi_neg_one h3) x y
  rw [abs_mul,abs_of_nonneg hc]
  by_cases he : spike j x y
  · have hn : ¬Disj x y := fun h => disjoint_no_spike j x y h he
    rw [ite_eq_left he,show collK x y=Ksoft x y from ite_eq_right hn]
    exact (mul_le_mul_of_nonneg_left (hs he) (Ksoft_nonneg_actual h3 x y)).trans_eq (by ring)
  · rw [ite_eq_right he,mul_zero,add_zero,mul_comm a]
    exact mul_le_mul_of_nonneg_left (ho he) hc

private theorem form_of_rows {X : Type*} [Fintype X] (μ : FiniteLaw X) (K : X→X→ℝ) {C : ℝ} (hC : 0≤C)
    (hr : ∀ x,μ.expect (fun y => |K x y|)≤C) (hc : ∀ y,μ.expect (fun x => |K x y|)≤C) (f g : X→ℝ) :
    |kernelForm μ μ K f g| ≤ C*nrm μ f*nrm μ g := by
  have hd := UpperReference.UpperStars.schur_kernel μ μ (fun x y => |K x y|) (fun _ _ => abs_nonneg _)
    hr hc (fun x => |f x|) (fun y => |g y|)
  have norm_abs (v : X→ℝ) : nrm μ (fun x => |v x|)=nrm μ v := by
    unfold nrm ip; congr 1; exact μ.expect_congr fun x => by simp only [←sq,sq_abs]
  rw [Real.sqrt_mul_self hC,norm_abs,norm_abs] at hd
  have e : kernelForm μ μ K f g = μ.expect (fun x => μ.expect (fun y => f x*(K x y*g y))) := by
    rw [kernelForm_apply]; simp only [FiniteLaw.expect_const_mul]
  rw [e]
  apply (μ.abs_expect_le _).trans
  refine (μ.expect_mono (fun x => (μ.abs_expect_le _).trans_eq ?_)).trans ((le_abs_self _).trans hd)
  apply μ.expect_congr; intro y; simp only [abs_mul]; ring

theorem score_deletion_priced (W : ℝ→ℝ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (h3 : p%4=3) (hp : 64≤p) (w : WeilBound (ZMod p)) (h6 : 6≤Fintype.card (ZMod p))
    (s : Fin 3→ℝ) (hsym : ∀ j,s (Fin.rev j)=s j)
    (spikes : ∀ j (x : Full p), Avoid x →
      (halfLaw h6).expect (fun y => if spike j x y then Ksoft x y else 0) ≤ s j)
    (ho : ∀ j (x y : Full p), ¬spike j x y → |W (score j x y)|≤a)
    (hs : ∀ j (x y : Full p), spike j x y → |W (score j x y)|≤a+b) (j : Fin 3) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => collK x y*W (score j x y)) f g| ≤
      (a*collisionPrice p+b*s j)*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  let cost (j : Fin 3) := a*collisionPrice p+b*s j
  let μ := halfLaw h6
  let K (k : Fin 3) (x y : Full p) := if Avoid x ∧ Avoid y then collK x y*W (score k x y) else 0
  have supported (x : Full p) (hx : μ.weight x≠0) : Avoid x := by by_contra hn; exact hx (halfLaw_weight_off h6 hn)
  have eq := PartV.CoherentDictionary.kernelForm_congr_support μ (fun x y => collK x y*W (score j x y)) (K j)
    (fun x y hx hy => (ite_eq_left ⟨supported x hx,supported y hy⟩).symm) f g
  have raw (k : Fin 3) (x : Full p) (hx : Avoid x) :
      μ.expect (fun y => |collK x y*W (score k x y)|) ≤ cost k := by
    apply (μ.expect_mono (fun y => magnitude k x y h3 W (ho k x y) (hs k x y))).trans
    rw [FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (balanced_row h3 hp w h6 x hx) ha)
      (mul_le_mul_of_nonneg_left (spikes k x hx) hb)
  have hC (k : Fin 3) : 0≤cost k := by
    obtain ⟨z,hz⟩ := injLabellings_G6_nonempty (F:=ZMod p) h6
    let x := toHalf z hz
    have hx : Avoid x := (labels_mem x).mp (by rwa [labels_toHalf])
    exact (μ.expect_nonneg fun _ => abs_nonneg _).trans (raw k x hx)
  have row (k : Fin 3) (x : Full p) : μ.expect (fun y => |K k x y|) ≤ cost k := by
    by_cases h : Avoid x
    · apply le_trans _ (raw k x h)
      exact μ.expect_mono (fun y => by by_cases hy : Avoid y <;> simp [K,h,hy]; positivity)
    · simpa only [K,h,false_and,ite_false,abs_zero,FiniteLaw.expect_const] using hC k
  have col (y : Full p) : μ.expect (fun x => |K j x y|) ≤ cost j := by
    have e (x : Full p) : K j x y=K (Fin.rev j) y x := by
      by_cases hx : Avoid x <;> by_cases hy : Avoid y <;> simp [K,hx,hy,collK_symm x y,score_swap j y x]
    simp only [e]; simpa only [cost,hsym] using row (Fin.rev j) y
  rw [eq]
  exact form_of_rows μ (K j) (hC j) (row j) col f g

theorem score_deletion_excess (W : ℝ→ℝ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (h3 : p%4=3) (hp : 64≤p) (w : WeilBound (ZMod p)) (h6 : 6≤Fintype.card (ZMod p))
    (ho : ∀ j (x y : Full p), ¬spike j x y → |W (score j x y)|≤a)
    (hs : ∀ j (x y : Full p), spike j x y → |W (score j x y)|≤a+b) (j : Fin 3) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => collK x y*W (score j x y)) f g| ≤
      deletionPrice p a b*nrm (halfLaw h6) f*nrm (halfLaw h6) g :=
  score_deletion_priced W a b ha hb h3 hp w h6 (fun _ => spikePrice p/prob (fullLaw p) Avoid)
    (fun _ => rfl) (fun k x _ => conditioned_spike k x h3 w h6) ho hs j f g

theorem score_deletion (W : ℝ→ℝ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (h3 : p%4=3) (hp : 64≤p) (w : WeilBound (ZMod p)) (h6 : 6≤Fintype.card (ZMod p))
    (ho : ∀ j (x y : Full p), ¬spike j x y → |W (score j x y)|≤a)
    (hs : ∀ j (x y : Full p), spike j x y → |W (score j x y)|≤b) (j : Fin 3) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => collK x y*W (score j x y)) f g| ≤
      deletionPrice p a b*nrm (halfLaw h6) f*nrm (halfLaw h6) g :=
  score_deletion_excess W a b ha hb h3 hp w h6 ho
    (fun k x y he => (hs k x y he).trans (le_add_of_nonneg_left ha)) j f g

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
