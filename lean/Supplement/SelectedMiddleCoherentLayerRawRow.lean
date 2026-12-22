module

public import Supplement.SelectedMiddleCoherentLayerMatchSum
public import Supplement.SelectedMiddleCoherentLayerMatchMean

/-! The raw 39-trace score on the induced six-label law has row at most
260/p. The output can be bounded pointwise on the feasible half, after
translation invariance removes the auxiliary dependence of the input mean. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD Sarkozy.PartV Sarkozy.PartV.CoherentDictionary
open Sarkozy.PositiveRoots.CoherentFrame Sarkozy.SpectralC.TwoLabel
open Matching (labels rawFeature halfFeature)

variable {p : ℕ} [Fact p.Prime]

noncomputable def rawForm (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :=
  kernelForm (L21.cut.halfLaw hn) (L21.cut.halfLaw hn) (traceScore (p:=p))

theorem single_trace_row (hp : 2^24≤p) (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (sc : Support × ℚ) (hs : sc∈dictionary39) (x : L21.Half→ZMod p) (hx : Function.Injective x) :
    |(L21.cut.halfLaw hn).expect (fun y=>Real.sqrt p*(trace sc.1 (L21.cut.glue x y)/(p:ℝ)))|≤100/(p:ℝ) := by
  let μ := L21.cut.halfLaw hn
  let L := halfFeature false sc.1
  let R := halfFeature true sc.1
  let a := μ.expect (fun y=>rawFeature R (labels y) 0)
  have e : μ.expect (fun y=>Real.sqrt p*(trace sc.1 (L21.cut.glue x y)/(p:ℝ))) =
      Real.sqrt p*((fieldLaw p).expect (rawFeature L (labels x))*a) := by
    simp only [Matching.unit_trace,ip,FiniteLaw.expect_const_mul]
    rw [expect_comm μ (fieldLaw p)]
    have row (t : ZMod p) : μ.expect (fun y=>rawFeature R (labels y) t)=a := Matching.physical_feature_invariant hn R t
    simp only [FiniteLaw.expect_const_mul]
    change Real.sqrt p*(fieldLaw p).expect (fun t=>rawFeature L (labels x) t * μ.expect (fun y=>rawFeature R (labels y) t))=_
    simp only [row,FiniteLaw.expect_mul_const]
  have hL : (univ.filter (fun i=>L i=true)).Nonempty := card_pos.mp (by
    have card := Matching.halfFeature_size sc hs false
    change 3≤(univ.filter (fun i=>L i=true)).card at card;omega)
  have lx : Function.Injective (labels x) := hx.comp MiddlePrimeInputs.halfAt21_bij.1
  have lw := Matching.feature_weil w L hL (labels x) lx
  have rb := Matching.physical_feature_mean hp hn true sc hs 0
  change |μ.expect _|≤_
  rw [e,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),←mul_assoc]
  exact (mul_le_mul lw rb (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem traceScore_row (hp : 2^24≤p) (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (x : L21.Half→ZMod p) (hx : Function.Injective x) :
    |(L21.cut.halfLaw hn).expect (traceScore x)|≤260/(p:ℝ) := by
  let μ := L21.cut.halfLaw hn
  let T := fun (sc : Support × ℚ) y=>Real.sqrt p*(trace sc.1 (L21.cut.glue x y)/(p:ℝ))
  have e (y) : traceScore x y=(dictionary39.map fun sc=>(sc.2:ℝ)*T sc y).sum := by
    change Real.sqrt p*(dictionary39.map fun sc=>(sc.2:ℝ)*(trace sc.1 (L21.cut.glue x y)/(p:ℝ))).sum=_
    rw [←List.sum_map_mul_left]
    apply congrArg List.sum;exact List.map_congr_left (fun _ _=>by unfold T;ring)
  have pull (D : List (Support×ℚ)) :
      μ.expect (fun y=>(D.map fun sc=>(sc.2:ℝ)*T sc y).sum)=(D.map fun sc=>(sc.2:ℝ)*μ.expect (T sc)).sum := by
    induction D with
    | nil => simp [FiniteLaw.expect_const]
    | cons h D ih => simp only [List.map_cons,List.sum_cons,FiniteLaw.expect_add,ih,FiniteLaw.expect_const_mul]
  change |μ.expect _|≤_
  rw [show traceScore x=fun y=>(dictionary39.map fun sc=>(sc.2:ℝ)*T sc y).sum from funext e,pull]
  apply (abs_map_sum _ _).trans
  calc _ ≤ (dictionary39.map (fun sc=>|(sc.2:ℝ)| *(100/(p:ℝ)))).sum := by
            apply List.sum_le_sum;intro sc hs;rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (single_trace_row hp w hn sc hs x hx) (abs_nonneg _)
       _ = _ := by
            rw [List.sum_map_mul_right]
            have mass := congrArg (fun x : ℚ=>(x:ℝ)) dictionary39_abs_sum
            simp only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat] at mass
            rw [mass];ring

theorem raw_constant (hp : 2^24≤p) (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f) :
    |rawForm hn f (fun _=>1)|≤(260/(p:ℝ))*nrm (L21.cut.halfLaw hn) f := by
  let μ := L21.cut.halfLaw hn
  let R := fun x=>μ.expect (traceScore x)
  have norm : nrm μ R ≤ 260/(p:ℝ) := by
    rw [←Real.sqrt_sq (show 0≤260/(p:ℝ) by positivity)]
    apply Real.sqrt_le_sqrt
    change μ.expect (fun x=>R x*R x)≤_
    rw [←μ.expect_const ((260/(p:ℝ))^2)]
    apply Peyre.expect_mono_ae;intro x hx
    have b := traceScore_row hp w hn x (Spectral.injective_of_halfLaw_ne_zero L21.cut hn hx)
    change |R x|≤_ at b
    rw [←sq]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b 2
  have eq : rawForm hn f (fun _=>1)=ip μ f R := by
    simp only [rawForm,kernelForm_apply,mul_one,ip,R]
    rfl
  rw [eq]
  exact (abs_ip_le μ f R).trans ((mul_le_mul_of_nonneg_left norm (nrm_nonneg _ _)).trans_eq (mul_comm _ _))

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
