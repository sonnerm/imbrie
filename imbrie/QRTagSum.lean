import imbrie.QRTagSumGuard
import imbrie.QRTagSumPack

/-! # QRTagSum · `TagSumW` from `ClsBudgetsW` (PDF Theorem 2.1)

Log: `QR_TAGSUM_log.md`. New file; nothing existing edited.

`tagSumW_of_budgets`: at `F3g Crec P q`, `T3g`, every `G`, `k`, every classification parameters `pr` with
`K_A ≥ 320000` and every oracle pair, `ClsBudgetsW` implies `TagSumW`. The proof follows PDF §2:
chronology (`QRTagSumClock`), guard containment (`QRTagSumGuard`), packing and numerics (`QRTagSumPack`),
assembled per Hall group.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRTagSum

open ImbrieModel PX QPT2Cat QPT2Cover
open QPBXTC CLEx QPBXTCCertP QPBXTCCertY QPBXTCCls QPClsWin QXFinal3 QPBXTCStop QUY2Erase QRYC

section Numerics
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}

/-- `|Q_u| ≤ 144978 n` at a capped shell (CBOX; the clause of `QPBXTCCert.coords_F3g`). -/
theorem card_Qu_le (hS : 0 < q.S) (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) :
    ((Qu (key (F3g Crec P q) γ ω L j i)).card : ℝ) ≤ 144978 * grade (F3g Crec P q) γ ω L j i := by
  have hx := QXFinal3.εX3g_pos (C := Crec) P q hS
  have hb := QXFinal.box_len_of_ctx (QXFinal.consts_X P.densityBound hx P le_rfl) rfl rfl
    (QPCBoxEx.ctxAll_fin P.densityBound hγ) L ω hf.1 hf.2.1 j i hf.2.2.1
  have hs := QPT2Cover.scale_le_grade (QXFinal.legal_X P.densityBound hγ) hf.1 hf.2.2.1
  have he : CD.scale (key (F3g Crec P q) γ ω L j i) = ((F3g Crec P q).P γ).a (j + 1) := rfl
  rw [he] at hs
  rw [QXFinal2.card_Qu_key]
  have h1 : ((PX.RP.boxG (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω) 0
      ((F3g Crec P q).runAt γ ω L j).2 ((F3g Crec P q).runAt γ ω L j).1.st i).len : ℝ) ≤
      144978 * ((((F3g Crec P q).P γ).a (j + 1) : ℕ) : ℝ) := by exact_mod_cast hb
  have h2 : ((((F3g Crec P q).P γ).a (j + 1) : ℕ) : ℝ) ≤
      (grade (F3g Crec P q) γ ω L j i : ℝ) := by exact_mod_cast hs
  linarith

/-- **PDF Corollary 2.3**: a core of clock `b.k + 2 ≤ j` has tag at most `(100/289) n`. -/
theorem tag_le (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {m : ℕ} (hm : m + 2 ≤ j) :
    ((((F3g Crec P q).P γ).a (m + 1) : ℕ) : ℝ) ≤ 100 / 289 * grade (F3g Crec P q) γ ω L j i := by
  have hs := QPT2Cover.scale_le_grade (QXFinal.legal_X P.densityBound hγ) hf.1 hf.2.2.1
  have he : CD.scale (key (F3g Crec P q) γ ω L j i) = ((F3g Crec P q).P γ).a (j + 1) := rfl
  rw [he] at hs
  have hA : ((F3g Crec P q).P γ).a = QPConstEx.aT := rfl
  rw [hA] at hs ⊢
  have h1 := (QPConstEx.aT_ratio (m + 1)).1
  have h2 := (QPConstEx.aT_ratio (m + 1 + 1)).1
  have h3 : QPConstEx.aT (m + 1 + 1 + 1) ≤ QPConstEx.aT (j + 1) :=
    QPConstEx.aT_strictMono.monotone (by omega)
  have h4 : (QPConstEx.aT (j + 1) : ℝ) ≤ grade (F3g Crec P q) γ ω L j i := by
    exact_mod_cast hs
  have h5 : (QPConstEx.aT (m + 1 + 1 + 1) : ℝ) ≤ QPConstEx.aT (j + 1) := by exact_mod_cast h3
  have h0 : (0 : ℝ) ≤ QPConstEx.aT (m + 1) := Nat.cast_nonneg _
  nlinarith

end Numerics

section Row
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}

/-- **A core owner of a retained row** (PDF Lemmas 2.2 and 2.4): `b.k + 2 ≤ j`, and the integer interval of
radius `K a_{b.k+1}` about a centre `y ∈ Q_u` lies in the component the owner's box lies in. -/
theorem core_row (hγ : (F3g Crec P q).InRange γ) {cut : CutFam (F3g Crec P q) γ} {k : YConsts}
    {pr : ClsPar} {zs ps : ZsO (F3g Crec P q) γ} (hBud : ClsBudgetsW (F3g Crec P q) γ cut k pr zs ps)
    {G : DRGeoP} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hf : CapFail (F3g Crec P q) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltYCx (F3g Crec P q) γ cut L ω j i t) (hne : lEvalC τ ≠ 0) {K : ℕ} (hK : (K : ℝ) ≤ pr.KA)
    {r : KRow} (hr : r ∈ (recY (F3g Crec P q) γ k (clsW (F3g Crec P q) γ pr zs ps) L ω j i t τ).rows)
    {b : PX.FH.BirthRec} (hok : OwnOK G (recY (F3g Crec P q) γ k (clsW (F3g Crec P q) γ pr zs ps) L ω j i t τ)
      r (.core b)) {w : ℤ}
    (hcomp : InCompW (F3g Crec P q) γ L (Reg (csW (F3g Crec P q) γ ω j i τ) pr.KA (tgF (F3g Crec P q) γ) w)
      (.core b)) :
    b.k + 2 ≤ j ∧ ∃ y : ℤ, y ∈ Qu (key (F3g Crec P q) γ ω L j i) ∧
      ↑(Finset.Icc (y - K * (tgF (F3g Crec P q) γ b : ℕ)) (y + K * (tgF (F3g Crec P q) γ b : ℕ))) ⊆
        Reg (csW (F3g Crec P q) γ ω j i τ) pr.KA (tgF (F3g Crec P q) γ) w := by
  obtain ⟨x, hx, hxr, hroot, hpst⟩ := retained_row hγ hBud hf hτ hne hr
  obtain ⟨hpiv, hbk, ⟨y, hy, hq⟩, -⟩ := hok
  obtain ⟨hbH, hbox⟩ := mem_piv_recC.mp (by simpa [QPBXTCCls.recY] using hpiv)
  subst hxr
  refine ⟨core_clock_le hτ hx hroot hbk, y, ?_⟩
  exact (core_interval hγ hf hx hpst hK hbH hbox hy hq hcomp |> fun h => ⟨h.1, h.2⟩)

end Row

section Assembly
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}

/-- **PDF Theorem 2.1: `TagSumW` from `ClsBudgetsW`** at `F3g`, `T3g`, for every `G`, `k`, oracle pair, and
every `pr` with `K_A ≥ 320000` (the instance `prPaper 320000 _` of `clsSlotsg_KP` has `K_A = 320000`; the
bound is false without a lower bound on `K_A`, the packing constant). Hall data and owner choices are
universally quantified exactly as in `TagSumW`. -/
theorem tagSumW_of_budgets (hS : 0 < q.S) (hγ : (F3g Crec P q).InRange γ) {cut : CutFam (F3g Crec P q) γ}
    {G : DRGeoP} {k : YConsts} {pr : ClsPar} {zs ps : ZsO (F3g Crec P q) γ} (hKA : (320000 : ℝ) ≤ pr.KA)
    (hBud : ClsBudgetsW (F3g Crec P q) γ cut k pr zs ps) :
    TagSumW (F3g Crec P q) γ cut (T3g Crec P q) G k pr zs ps := by
  intro L ω j i t hf τ hτ hne H own hown
  have hCsig : (kOf (T3g Crec P q) (F3g Crec P q) γ).Csig = 45742 := rfl
  have hGH : (kOf (T3g Crec P q) (F3g Crec P q) γ).GH = 77760 := rfl
  rw [hCsig]
  set e := key (F3g Crec P q) γ ω L j i with he
  set n : ℝ := (grade (F3g Crec P q) γ ω L j i : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hKn : ((320000 : ℕ) : ℝ) ≤ pr.KA := by simpa using hKA
  -- per-row facts
  have hcore : ∀ v b, own v = .core b → b.k + 2 ≤ j ∧ ∃ y : ℤ, y ∈ Qu e ∧
      ↑(Finset.Icc (y - (320000 : ℕ) * (tgF (F3g Crec P q) γ b : ℕ))
        (y + (320000 : ℕ) * (tgF (F3g Crec P q) γ b : ℕ))) ⊆
        Reg (csW (F3g Crec P q) γ ω j i τ) pr.KA (tgF (F3g Crec P q) γ)
          (endS ((recY (F3g Crec P q) γ k (clsW (F3g Crec P q) γ pr zs ps) L ω j i t τ).rows.get v)
            (H.side v)) := by
    intro v b hb
    have h := hown v
    rw [hb] at h
    exact core_row hγ hBud hf hτ hne hKn (List.get_mem _ v) h.1 h.2
  have hM : ∀ v, ((tagW (F3g Crec P q) γ (own v) : ℕ) : ℝ) ≤ 100 / 289 * n := by
    intro v
    cases hb : own v with
    | free s => simp only [tagW]; push_cast; positivity
    | core b => exact tag_le hγ hf (hcore v b hb).1
  have hQ := card_Qu_le (Crec := Crec) (P := P) hS hγ hf
  have hℓu : (CD.lo e + 1 : ℤ) ≤ max (CD.hi e) (CD.lo e + 1) := le_max_right _ _
  have hUL : (((max (CD.hi e) (CD.lo e + 1) - (CD.lo e + 1) : ℤ)) : ℝ) ≤ 144978 * n := by
    have h1 : ((max (CD.hi e) (CD.lo e + 1) - (CD.lo e + 1) : ℤ)) ≤ ((Qu e).card : ℤ) := by
      simp only [Qu, Int.card_Icc]
      omega
    have h2 : (((max (CD.hi e) (CD.lo e + 1) - (CD.lo e + 1) : ℤ)) : ℝ) ≤ (((Qu e).card : ℤ) : ℝ) := by
      exact_mod_cast h1
    simp only [Int.cast_natCast] at h2
    exact h2.trans hQ
  have key := assembly_abs H.D H.grp (fun v => tagW (F3g Crec P q) γ (own v))
    (fun v => Reg (csW (F3g Crec P q) γ ω j i τ) pr.KA (tgF (F3g Crec P q) γ)
      (endS ((recY (F3g Crec P q) γ k (clsW (F3g Crec P q) γ pr zs ps) L ω j i t τ).rows.get v) (H.side v)))
    320000 (by norm_num) (CD.lo e + 1) (max (CD.hi e) (CD.lo e + 1)) hℓu (100 / 289 * n)
    (by positivity) hM
    (fun v w hg hvw => Set.disjoint_left.mpr fun y hy hy' => reg_disj (H.sep v w hg hvw) hy hy')
    (by
      intro v hv
      cases hb : own v with
      | free s => exact absurd (by simp [tagW, hb]) hv
      | core b =>
        obtain ⟨-, y, hyQ, hsub⟩ := hcore v b hb
        have hyQ' := Finset.mem_Icc.mp hyQ
        refine ⟨y, by omega, by omega, ?_⟩
        simpa [tagW, tgF, hb] using hsub)
  refine key.trans ?_
  have hD : H.D ≤ 77760 := by have := H.D_le; rwa [hGH] at this
  have h1 : (((max (CD.hi e) (CD.lo e + 1) - (CD.lo e + 1) : ℤ)) : ℝ) / (2 * ((320000 : ℕ) : ℝ)) ≤
      144978 * n / (2 * ((320000 : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_right hUL (by positivity)
  have h2 : (H.D : ℝ) * ((((max (CD.hi e) (CD.lo e + 1) - (CD.lo e + 1) : ℤ)) : ℝ) / (2 * ((320000 : ℕ) : ℝ)) +
      100 / 289 * n) ≤ (H.D : ℝ) * (144978 * n / (2 * ((320000 : ℕ) : ℝ)) + 100 / 289 * n) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  exact h2.trans (total_arith H.D hD n hn0)

end Assembly

end QRTagSum


