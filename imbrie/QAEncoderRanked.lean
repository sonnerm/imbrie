import imbrie.QAEncoderOpaqueMass
import imbrie.QAEncoderOverlap
import imbrie.QAEncoderTerminalJump
import imbrie.QAEncoderRank
import imbrie.QAEncoderReserveMass

/-! # A charge using only intervening changes of reference values

The criterion here concerns a single physical site at two specified
connector addresses. The fee for a witness event is the length of its
region, regardless of how many branches or pairs of addresses use it.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX

namespace QAEncoder.Launch.Events
variable {L : ℕ} {ι : Type} (e : Launch.Events ι)

def Covers (cells : QPCodex.CellRule.Cells L) (g : QPBXEncF.Gd) (pl : Config L) (τ : QPBXTC.CLEx L) : Prop :=
  ∀ p ∈ addresses τ [], ∀ r ∈ addresses τ [], p <+: r → p ≠ r →
    ∀ x : Fin L, ResetAt τ g pl p x → (x.val : ℤ) ∈ jumpSites τ.toL cells g r →
      ∀ z ∈ jumpHull τ.toL cells g p, z ∈ jumpHull τ.toL cells g r → e.Between p r z

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder} {j : ℕ}
local notation "F" => QXFinal3.F3g Crec P q

theorem fixed_ranked (hγ : (F).InRange γ) {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (QPBXTC.texShellAtC F γ ω L j i t))
    (cells : QPCodex.CellRule.Cells L) {u v : Config L} {g : QPBXEncF.Gd} (h : Thread.Witness τ false ∅ g u v)
    (he : e.Covers cells g ((F).plus L) τ) :
    Trace.fixedWindow cells (QPBXEncF.usubF τ.toL) g τ.toL [] ≤
      4689 * QPT2Cover.grade F γ ω L j i + 4 * e.price := by
  let B := addresses τ []
  let H := jumpHull τ.toL cells g
  let T := terminal τ cells g ((F).plus L)
  let A := Protected τ cells g ((F).plus L)
  let D := fun p => if A p then H p else ∅
  have hr := physical hτ
  have hs := Thread.physical_slots hτ
  have hh : ∀ p ∈ B, Inside τ.toL p (H p) :=
    envelop τ.toL cells g τ [] (QPBXEncG.atP_nil _) hr
  have hd : ∀ p ∈ B, Inside τ.toL p (D p) := by
    intro p hp
    obtain ⟨b,hp,hb,hh⟩ := hh p hp
    refine ⟨b,hp,hb,?_⟩
    unfold D
    split
    · exact hh
    · exact empty_subset _
  have ha : ∀ p ∈ B, ∀ r ∈ B, p <+: r → p ≠ r →
      ∀ z ∈ D p, z ∈ D r → e.Between p r z := by
    intro p hp r hq hpr hn z hz hz'
    obtain ⟨b,hb,_⟩ := hh p hp
    by_cases h₁ : A p
    · rw [show D p = H p from ite_eq_left h₁] at hz
      have hrz : z ∈ H r := by
        unfold D at hz'
        split at hz'
        · exact hz'
        · cases notMem_empty z hz'
      have hnd : ¬Disjoint (H p) (H r) := fun hdi => disjoint_left.mp hdi hz hrz
      obtain ⟨p',hp',_,_,x,hx,hx'⟩ := recharged _ _ _ _ (mem_singleton_self p)
        hpr hn h₁ ⟨b,hb⟩ hnd
      have hx₀ := mem_singleton.mp hp'
      subst p'
      exact he p hp r hq hpr hn x hx' hx z hz hrz
    · simp [D,h₁] at hz
  have sum_bound : (∑ p ∈ B, (H p).card) ≤
      (∑ p ∈ B, (D p).card) + (∑ p ∈ B, T p) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    change _ ≤ _ + (if A p then 0 else (H p).card)
    unfold D
    by_cases h₁ : A p <;> simp [h₁]
  have pc := e.packed hγ hf hτ B D hd ha
  have fc := charge τ.toL cells g τ [] false ∅ u v hs (QPBXEncG.atP_nil _) h.program
  have hc := Thread.physical_clipped (QXFinal.legal_X P.densityBound hγ) hf.1 hτ
  have tc := terminal_sum cells g ((F).plus L) hγ hf hτ τ [] false ∅ u v
    (atC_nil _) (QPBXTCStruct.clt_root F γ ω L _ j i t τ hτ) hs hr hc h
  have oc := Opaque.total_root hγ hf hτ
  have rc := Reserve.total_root hγ hf hτ
  dsimp only [B,H,T] at pc sum_bound
  omega

end QAEncoder.Launch.Events
