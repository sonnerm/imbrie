import imbrie.QRM7W7TC
import imbrie.QRM7W6P
import imbrie.QPT2CatCode
import imbrie.QPBXTerms
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QPClsWin
import imbrie.QRL6

/-! # QRM7W7TD · W6's `StopFamRK (3/20) 4` at F3g (W7's family with class set `{non-root ∧ zsQ₀}`)

Round of 2026-12-09. Log: `QR_M7_W7OWN_log.md`. New file. The proof is `QRM7W7K.zspanFamRK_F3g`'s, with the
class set `{x | effF … = some .zspan}` replaced by `{x | rootInfo τ ≠ some σ_x ∧ zsQ₀ σ_x}` (that proof reads only
these two facts of a copy), and with the three W7 leaves now proved: `W7OwnStop` (`QRM7W7TC.w7OwnStop_F3g`),
`W7CrowdStmtK` (`w7k_crowdK_F3g` ∘ `w7x_noInside`), `W7AntiStmt` (`w7x_anti`), `SpineStmt` from
`QPBXTCCresFin.spine_F3g`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cat QPBXT QXFinal3

namespace QRM7
open PX.FH QPBXTCCertYC QPClsWin QRL6
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`StopFamRK` at F3g, `Z = zsQ₀`, `W = 3/20`, `K = 4`**, given `InRange γ` only. -/
theorem stopFamRK_F3g (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    StopFamRK (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) (3 / 20) 4 := by
  have hS := QPBXTCCresFin.spine_F3g hγ
  have hO := w7OwnStop_F3g P hγ
  have hC := w7k_crowdK_F3g P hγ (w7x_noInside P hγ hS)
  have hA := w7x_anti P hγ hS hO
  intro L ω j i t hf τ hτ hne
  have hleg := QXFinal.legal_X P.densityBound hγ
  set tl := tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ with htl
  have hmap : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).map Prod.snd = tl :=
    QRL6F.pfTagP_map_snd _ _ τ []
  have hlen : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length = tl.length := by
    rw [← hmap]; simp
  have hw := (QRL6D.chainClockR (F3g Crec P QUConst.qStar) γ
    (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t hf τ hτ hne).1
  have hget : ∀ x : Fin tl.length, ∃ e, (tagPF (F3g Crec P QUConst.qStar) γ ω τ)[x.val]? = some e ∧
      e.2 = tl.get x := by
    intro x
    have h1 : tl[x.val]? = some (tl.get x) := by simp
    have h2 : tl[x.val]? = ((tagPF (F3g Crec P QUConst.qStar) γ ω τ).map Prod.snd)[x.val]? := by
      rw [hmap]
    rw [h2, List.getElem?_map] at h1
    obtain ⟨e, he, he2⟩ := Option.map_eq_some_iff.mp h1
    exact ⟨e, he, he2⟩
  set pos : Fin tl.length → List ℕ := fun x =>
    (((tagPF (F3g Crec P QUConst.qStar) γ ω τ)[x.val]?).map fun e => e.1.drop 2 ++ [0]).getD [] with hpos
  set S : Finset (Fin tl.length) := Finset.univ.filter fun x =>
    rootInfo τ ≠ some (tl.get x).1 ∧ QRL6V2.zsQ₀ Crec P γ L ω j i t τ (tl.get x).1 with hS
  have key : ∀ x ∈ S, ∃ (e : List ℕ × SInfo L × KRow) (q : List ℕ),
      (tagPF (F3g Crec P QUConst.qStar) γ ω τ)[x.val]? = some e ∧ pos x = q ++ [0] ∧
      W7Ent (F3g Crec P QUConst.qStar) γ (2 / 3) L ω j i t τ e q ∧
      QPBXY.StopAt (F3g Crec P QUConst.qStar) γ (2 / 3) L ω j i (q ++ [0]) ∧
      (∃ y, QUY1Tree.sub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) = some y) ∧
      (gr tl x : ℝ) ≤ 4 * QUY1Tree.msub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) := by
    intro x hx
    obtain ⟨e, he, he2⟩ := hget x
    obtain ⟨hr, hz⟩ := (Finset.mem_filter.mp hx).2
    have hemem : e ∈ tagPF (F3g Crec P QUConst.qStar) γ ω τ := List.mem_of_getElem? he
    have e21 : e.2.1 = (tl.get x).1 := by rw [he2]
    rw [← e21] at hr hz
    obtain ⟨q, hq, -⟩ := QRL6G.tagPF_shO hτ hemem hr
    have hE : W7Ent (F3g Crec P QUConst.qStar) γ (2 / 3) L ω j i t τ e q := ⟨hemem, hr, hz, hq⟩
    obtain ⟨h1, h2, h3⟩ := w7k_entry (by norm_num) hleg hO hC hf hτ hne hE
    refine ⟨e, q, he, ?_, hE, h1, h2, ?_⟩
    · simp only [hpos, he, Option.map_some, Option.getD_some, hq]
      simp
    · unfold gr
      rw [← e21]; exact h3
  refine ⟨S.image pos, pos, ?_, ?_, ?_⟩
  · intro x hr hz
    have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hz⟩
    obtain ⟨e, q, -, hp, -, -, -, h3⟩ := key x hx
    exact ⟨Finset.mem_image_of_mem _ hx, by rw [hp]; exact h3⟩
  · intro f hf'
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hf'
    obtain ⟨e0, q0, he0, hp0, hE0, -⟩ := key x0 hx0
    have hcnt := QRL6F.pfTagP_cnt _ _ τ [] hw ([0, 0] ++ q0)
    have hfin := QRL6F.pfCard_fin (tagPF (F3g Crec P QUConst.qStar) γ ω τ)
      (fun a => a.1 = [0, 0] ++ q0)
    have hlt : ∀ x : Fin tl.length, x.val < (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length :=
      fun x => by rw [hlen]; exact x.2
    have hmem : ∀ x ∈ S.filter (fun x => pos x = pos x0),
        ((tagPF (F3g Crec P QUConst.qStar) γ ω τ).get (⟨x.val, hlt x⟩ :
          Fin (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length)).1 = [0, 0] ++ q0 := by
      intro x hx
      obtain ⟨hxS, hxp⟩ := Finset.mem_filter.mp hx
      obtain ⟨e, q, he, hp, hE, -⟩ := key x hxS
      rw [hp, hp0] at hxp
      have hq : q = q0 := List.append_cancel_right hxp
      subst hq
      have : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).get ⟨x.val, hlt x⟩ = e := by
        simpa [List.getElem?_eq_getElem (hlt x)] using he
      rw [this]; exact hE.2.2.2
    refine le_trans (Finset.card_le_card (t := S.filter fun x => pos x = pos x0) fun v hv => ?_) ?_
    · obtain ⟨-, hv1, hv2⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩, hv2⟩
    calc (S.filter fun x => pos x = pos x0).card
        ≤ (Finset.univ.filter fun v : Fin (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length =>
            ((tagPF (F3g Crec P QUConst.qStar) γ ω τ).get v).1 = [0, 0] ++ q0).card :=
          Finset.card_le_card_of_injOn (fun x => (⟨x.val, hlt x⟩ :
            Fin (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length))
            (fun x hx => by
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
              exact hmem x hx)
            (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
      _ ≤ 3 := by
        have h2 : List.countP (fun a : List ℕ × SInfo L × KRow =>
            @decide (a.1 = [0, 0] ++ q0) (Classical.propDecidable _))
            (tagPF (F3g Crec P QUConst.qStar) γ ω τ) ≤ 3 := by convert hcnt
        convert hfin.le.trans h2
  · refine le_trans (QUTreeF3.wMass_F3g (Crec := Crec) P QUConst.qStar hγ hf
      (Fs := S.image pos) ⟨?_, ?_, ?_⟩) le_rfl
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨e, q, -, hp', -, -, h2, -⟩ := key x hx
      rw [hp']; exact h2
    · intro p hp p' hp' hne' hpre
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨e, q, -, hp1, hE, -⟩ := key x hx
      obtain ⟨e', q', -, hp2, hE', -⟩ := key x' hx'
      rw [hp1, hp2] at hne' hpre
      exact hA L ω j i t hf τ hτ hne e e' q q' hE hE' (fun h => hne' (by rw [h])) hpre
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨e, q, -, hp', -, h1, -⟩ := key x hx
      rw [hp']; exact h1


/-- **W6 `BudPrebR` at F3g with no open leaf** (`ProjWideR` from `QRM7W6P.projWideR_F3g`). -/
theorem w6_budPrebR_F3g_final (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (KA p' : ℝ) :
    BudPrebR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ)
        (psProj (F3g Crec P QUConst.qStar) γ)) :=
  w6_budPrebR_F3g P hγ KA p' (projWideR_F3g P hγ) (stopFamRK_F3g P hγ)

end QRM7
