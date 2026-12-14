import imbrie.QAPairGeoInv
import imbrie.QAPairGeoSingle
import imbrie.QPT2CatDef

/-! # The geometric boxes supply a hard mask over every physical visit -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QPT2Cat

namespace QAPair
variable {L : ℕ} {e : CD.Key} {W us C : ℝ}
variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ} {μ : ℤ → Bool}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

def source (ε : ℝ) : QRS4C.Sec := ⟨1 + ε ^ 155, ε ^ 155, ε ^ 155⟩

theorem interval (hγ : (F₀).InRange γ) (L : ℕ) {Q : Finset ℤ} (hQ : ∃ d, Q = CD.box d)
    {x y : crd Q → ℝ} {S : Finset (crd Q)}
    (hx : PhysicalMask ((F₀).n γ).τ0 μ Q x) (hy : PhysicalMask ((F₀).n γ).τ0 μ Q y)
    (hW : 2 ≤ W) (hu : 0 ≤ us) (hu' : us ≤ 159) (hC : 1 ≤ C)
    (hfee : 1 ≤ W * ε₀ ^ (us / C)) (hoff : ∀ j, j ∉ S → x j = y j)
    (tb : crd Q → (FC.fstartY ((F₀).Pr γ (ofSample Q x)) ((F₀).n γ) μ
      (ofSample Q x) 0 L ((F₀).plus L)).st.aIdx → ℝ) :
    QFEcFrz.Inv W ε₀ us S (dist C) (fun k => |x k-y k|) (source ε₀) tb
      (QFEtStart.startIso (F₀).bp ((F₀).P γ) ((F₀).n γ) μ (ofSample Q x) (ofSample Q y)
        (ofSample Q x) (ofSample Q y) 0 L ((F₀).plus L)) := by
  obtain ⟨d,rfl⟩ := hQ
  have hFT : (QPConstEx.FT P.densityBound).InRange γ := QPConstEx.inRange_of_c hγ
  obtain ⟨hε, he⟩ := QPConstEx.eps_of_inRange hFT
  have h1 : ε₀ ≤ 1 := (he.le.trans (QPConstEx.εb_le_half _)).trans (by norm_num)
  exact start_mask (F := F₀) (γ := γ) (e := d) (by linarith) hε h1 hu (by linarith)
    hfee hoff (geo_prefix (e := d) hγ L hx hy hW hu' hC hoff) tb

theorem is_interval (e : CD.Key) : ∃ d, QuC e = CD.box d := by
  unfold QuC
  split
  · exact ⟨e,rfl⟩
  · exact ⟨(0,CD.lo e + 1,CD.hi e),rfl⟩

theorem geo_mask {T : T2Par} {F : QPRun.RuleFam} {c : T2Class}
    {w : crd (QuC e) → ℝ} (hτ : (F.n γ).τ0 ≤ 1) (h : w ∈ QPBXTCCertP.domR T F γ L e c) :
    PhysicalMask (F.n γ).τ0 (maskFn (Qu e) c) (QuC e) w := by
  intro i hi
  by_cases hm : i ∈ Qu e
  · refine ⟨(h.1 i hm).2.1, fun hh => h.2.1 i ?_ hm⟩
    simpa [maskFn, hm] using hh
  · have hn : i ∉ QuC e := by rw [mem_QuC_iff]; simp [hm]; omega
    simp only [transverse, ofSample, dite_eq_right hn, abs_one]
    exact ⟨le_rfl,fun _ => hτ⟩

end QAPair
