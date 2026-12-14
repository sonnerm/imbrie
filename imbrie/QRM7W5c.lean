import imbrie.QRM7W5b
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QXFinal3
import imbrie.PPDefs

/-! # QRM7W5c · M7 W5: `HistSpanR` at F3g (the key-span bound is already in the tree)

Round of 2026-12-09 (night). Log: `QR_M7_W6_log.md` §1. New file.

The "key-span lemma" the earlier reviewer could not find is CBOX's box bound `|Q_u| ≤ 144978 · a_{j+1}`
(`QXFinal.box_len_of_ctx`, used verbatim by `QPBXTCCert.coords_F3`/`QPBXTCCert.coords_F3g`) together with
`a_{j+1} ≤ n` (`QPT2Cover.scale_le_grade`). Births of `histF` have clock `< j` and `B ⊆ S`, `S` meets `Q`,
`|S| ≤ ⌊G a_{k+1}⌋` (`QPBX.rec_facts`), `G = 216`. Hence the left ends of the cores lie in
`[Q.lo − 216 n, Q.hi + 216 n]`, an interval of length `≤ (144978 + 432) n`.

* `qu_card_F3g`: `|Q_u| ≤ 144978 n` at a capped shell of `F3g` (needs `0 < q.S`, as `coords_F3g`; `ε_x > 0` cannot be read off the
  range because the range is an `rpow`).
* `histSpanR_F3g : (F3g …).InRange γ → HistSpanR (F3g …) γ 145410`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cat QPT2Cover QPT2Code QXFinal3

namespace QRM7

open PP PX.FH

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}

/-- **CBOX at F3g**: `|Q_u| ≤ 144978 n` at a capped shell. -/
theorem qu_card_F3g (hS : 0 < q.S) (hγ : (F3g Crec P q).InRange γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx)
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
  have h2 : ((((F3g Crec P q).P γ).a (j + 1) : ℕ) : ℝ) ≤ (grade (F3g Crec P q) γ ω L j i : ℝ) := by
    exact_mod_cast hs
  linarith

/-- The sites of `Q = QIv e` as an integer interval: `Q.hi − Q.lo ≤ |Q_u|`. -/
theorem w5c_qiv_len (e : CD.Key) : (QIv e).hi - (QIv e).lo ≤ ((Qu e).card : ℤ) := by
  rw [card_Qu, mQ]
  simp only [QIv]
  omega

/-- **`HistSpanR` at F3g** with `C_R = 145410 = 144978 + 2·216` (CBOX's `|Q_u| ≤ 144978 n`, `G = 216`):
every birth of `histF` has clock `< j`, `B ⊆ S`, `S` meets `Q`, `|S| ≤ ⌊216 a_{k+1}⌋ ≤ 216 n`, so the left
end of its core lies in `[Q.lo − 216 n, Q.hi + 216 n]`. -/
theorem histSpanR_F3g (hS : 0 < q.S) (hγ : (F3g Crec P q).InRange γ) :
    HistSpanR (F3g Crec P q) γ 145410 := by
  intro L ω j i t hf
  set n : ℝ := (grade (F3g Crec P q) γ ω L j i : ℝ) with hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hQ := qu_card_F3g hS hγ L ω j i t hf
  have hQ' := w5c_qiv_len (key (F3g Crec P q) γ ω L j i)
  have hQr : (((QIv (key (F3g Crec P q) γ ω L j i)).hi : ℤ) : ℝ) - (QIv (key (F3g Crec P q) γ ω L j i)).lo ≤
      144978 * n := by
    have : (((QIv (key (F3g Crec P q) γ ω L j i)).hi - (QIv (key (F3g Crec P q) γ ω L j i)).lo : ℤ) : ℝ) ≤
        (((Qu (key (F3g Crec P q) γ ω L j i)).card : ℤ) : ℝ) := by exact_mod_cast hQ'
    push_cast at this
    linarith
  have hQle := (QIv (key (F3g Crec P q) γ ω L j i)).le
  have hQle' : (((QIv (key (F3g Crec P q) γ ω L j i)).lo : ℤ) : ℝ) ≤ (QIv (key (F3g Crec P q) γ ω L j i)).hi := by
    exact_mod_cast hQle
  have hs := QPT2Cover.scale_le_grade (QXFinal.legal_X P.densityBound hγ) hf.1 hf.2.2.1
  have hsc : CD.scale (key (F3g Crec P q) γ ω L j i) = ((F3g Crec P q).P γ).a (j + 1) := rfl
  rw [hsc] at hs
  refine ⟨((QIv (key (F3g Crec P q) γ ω L j i)).lo : ℝ) - 216 * n,
    (((QIv (key (F3g Crec P q) γ ω L j i)).hi : ℝ) - (QIv (key (F3g Crec P q) γ ω L j i)).lo) + 432 * n,
    by nlinarith, by nlinarith, ?_⟩
  intro b hb
  obtain ⟨hk, -, hBS, hmeet, hlen⟩ := QPBX.rec_facts (QXFinal.legal_X P.densityBound hγ) hf.1 L j
    (key (F3g Crec P q) γ ω L j i) b hb
  have hmono : (F3g Crec P q).par.a (b.k + 1) ≤ (F3g Crec P q).par.a (j + 1) := by
    have h4 := I1HistAdm.ofReg_mono (F3g Crec P q).par (show b.k ≤ j by omega)
    simpa only [FPar.ofReg] using h4
  have htg : ((F3g Crec P q).par.a (b.k + 1) : ℝ) ≤ n := by
    have : (F3g Crec P q).par.a (b.k + 1) ≤ grade (F3g Crec P q) γ ω L j i := hmono.trans hs
    rw [hn]; exact_mod_cast this
  have hg : (b.S.len : ℝ) ≤ 216 * ((F3g Crec P q).par.a (b.k + 1) : ℝ) := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr hlen
    have h2 := QPBX.gG_le (F3g Crec P q).par b.k
    rw [QRYC.F3_Gg] at h2
    exact h1.trans h2
  have hSlen : ((b.S.hi : ℝ) - b.S.lo + 1) ≤ 216 * n := by
    have h1 : (b.S.hi - b.S.lo + 1 : ℤ) ≤ (b.S.len : ℤ) := by
      simp only [Iv.len]; omega
    have h2 : ((b.S.hi - b.S.lo + 1 : ℤ) : ℝ) ≤ ((b.S.len : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  obtain ⟨hm1, hm2⟩ := hmeet
  obtain ⟨hB1, hB2⟩ := hBS
  have hBle := b.B.le
  have e1 : ((b.S.lo : ℤ) : ℝ) ≤ b.B.lo := by exact_mod_cast hB1
  have e2 : ((b.B.hi : ℤ) : ℝ) ≤ b.S.hi := by exact_mod_cast hB2
  have e3 : ((b.B.lo : ℤ) : ℝ) ≤ b.B.hi := by exact_mod_cast hBle
  have e4 : (b.S.lo : ℝ) ≤ (QIv (key (F3g Crec P q) γ ω L j i)).hi := by exact_mod_cast hm1
  have e5 : ((QIv (key (F3g Crec P q) γ ω L j i)).lo : ℝ) ≤ b.S.hi := by exact_mod_cast hm2
  constructor <;> nlinarith

end F3g

end QRM7
