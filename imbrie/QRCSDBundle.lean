import imbrie.QRCSDShape
import imbrie.I1OpRun
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Price

/-! # QRCSDBundle · the CD hypothesis bundle derived from the gate (b) context (`QR_ADVISOR.md` §14 item 4)

Log: `QR_CSDBUNDLE_log.md`. At a pad birth `τ` of `CDRelAtomPt` / `CollarStripPad` (row witness `hW`, point `y` with
`PtD`, clock `1 ≤ t`, `τ : TIx L (birthsAt (decH r.1) t)` with `padBeyond s e (tB τ)` and an assigned non-table
atom `i` of `passD`), the local instance of `passD_eq_LRun` is `(ω', μ', H', fl) = (ofBox e y, maskL e r, decH r.1,
fun _ => id)`. What is kept here: `birth_meets` (a local birth of clock `k` has `k ≤ j` and its guard meets `Qiv e`),
`histQ` (the nondegenerate form), `KeyBd` and `keyBd_half` (the pad side's half of the key bounds). The other clauses of the
bundle (H1-H4, `hist`, `histW_le`, `LocLegal`, `HLink`, `SingPad`, `cdHypR`, `bundle_of_gate`, the class forms) were
removed as unused (now in the attic). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCSD

open ImbrieModel PX.RS I1OpRun QPRun QPT1Price QPRLT1

variable {L : ℕ}

namespace Bundle

/-- A local birth of clock `k` has `k ≤ j` and its guard meets `Qiv e` (`QUGSep.mem_loc`). -/
theorem birth_meets {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) {k : ℕ}
    {b : PP.Iv × PP.Iv × PP.Iv} (hb : b ∈ birthsAt (decH r.1) k) : b.2.2.Meets (Qiv e) ∧ k ≤ j := by
  obtain ⟨β, hβ, hk, rfl⟩ := I1TAdm.mem_birthsAt.1 hb
  have := (QUGSep.mem_loc hW).1 hβ
  exact ⟨this.2.1, by omega⟩

/-- `histQ`, with the nondegenerate key `lo e + 1 ≤ hi e` (`Meets (Qiv e)` is then the two inequalities). -/
theorem histQ {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) (hlh : CD.lo e + 1 ≤ CD.hi e) :
    ∀ k, ∀ b ∈ birthsAt (decH r.1) k, b.2.2.lo ≤ CD.hi e ∧ CD.lo e + 1 ≤ b.2.2.hi := by
  intro k b hb
  have h := (birth_meets hW hb).1
  simp only [PP.Iv.Meets, Qiv] at h
  have : min (CD.lo e + 1) (CD.hi e) = CD.lo e + 1 := min_eq_left hlh
  omega

/-- The key bounds `LinkOfBirthStmt` needs (and H1 needs): `Q` nonempty inside `Λ`. -/
def KeyBd (L : ℕ) (e : CD.Key) : Prop := 0 ≤ CD.lo e ∧ CD.lo e + 1 ≤ CD.hi e ∧ CD.hi e < L

/-- **What the gate gives of the key bounds: the pad side's own half.** The assigned non-table atom has a booking
site `z ∈ clip L B_τ` (`clipB_nonempty`), and `padBeyond` puts it beyond the collar: on `L`, `0 ≤ z < lo e`; on `R`,
`hi e + 1 < z < L`. The other halves (`lo + 1 ≤ hi`, and `hi < L` resp. `0 ≤ lo`) are NOT given. -/
theorem keyBd_half {s : Side} {e : CD.Key} {B : PP.Iv} (hpad : padBeyond s e B) (hne : (clip L B).Nonempty) :
    (s = .L → 0 ≤ CD.lo e - 1) ∧ (s = .R → CD.hi e + 2 < (L : ℤ)) := by
  obtain ⟨z, hz⟩ := hne
  have h := mem_clip.1 hz
  have h0 := z.2
  constructor <;> intro hs <;> subst hs <;> simp only [padBeyond] at hpad <;> omega

end Bundle

end QRCSD
