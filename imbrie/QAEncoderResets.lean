import imbrie.QAEncoderLocate
import imbrie.QAEncoderNoCross
import imbrie.QAEncoderCarrier
import imbrie.QAEncoderClipping
import imbrie.QAEncoderWitness

/-! # Which jumps can charge a second time?

At a shell with tracked sites in the principal, no connector jump
hull reaches back into the reading window. The actual connector
configuration has the reference value throughout the complementary
region. Thus, if a later jump touches the same hull, some site on that
later jump has changed away from the reference along the descendant path.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX

namespace QAEncoder.Launch
open Trace Thread
variable {L m : ℕ}

theorem separate {D : Finset ℤ} {W : Finset (Fin L)} (hw : PKOutputs.IsInterval W)
    (hd : ¬ QPBXT.img W ⊆ QREBGuide.hullI D) : Disjoint (QREBGuide.hullI (D \ QPBXT.img W)) (QPBXT.img W) := by
  rw [disjoint_left]
  intro z hz hwz
  obtain ⟨l,hl,r,hr,h₁,h₂⟩ := bracket hz
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hl
  obtain ⟨hr,hn'⟩ := mem_sdiff.mp hr
  apply hd
  intro x hx
  refine hull_of_between hl hr ?_ ?_
  · by_contra! hh
    exact hn (hull_inside hw (Subset.refl _) (hull_of_between hx hwz hh.le h₁))
  · by_contra! hh
    exact hn' (hull_inside hw (Subset.refl _) (hull_of_between hwz hx h₂ hh.le))

variable (root : QPBXT.LEx L) (actual : QPBXTC.CLEx L) (cells : QPCodex.CellRule.Cells L)
  (g : QPBXEncF.Gd) (pl : Config L)

def jumpSites (p : List ℕ) : Finset ℤ :=
  match QPBXEncG.atP root p with
  | some a => (g.chI p \ QPCodex.CellRule.dropped (cells p) (QPBXEncF.usubF root) a) ∩ QPBXEncF.usubF a
  | none => ∅

theorem jump_hull (p : List ℕ) : jumpHull root cells g p = QREBGuide.hullI (jumpSites root cells g p) := by
  unfold jumpHull jumpSites
  cases QPBXEncG.atP root p with
  | none => simp only [QREBGuide.hullI, Finset.not_nonempty_empty, ↓reduceDIte]
  | some _ => rfl


/-- A nonzero diagonal reading of a connector with the reference value
at a specified physical site. -/
def ResetAt (p : List ℕ) (x : Fin L) : Prop :=
  ∃ a u J, atC actual p = some a ∧ Slots a ∧ Clipped pl a ∧ u x = pl x ∧
    Witness a false J (focus g p) u u

def Protected (p : List ℕ) : Prop :=
  ∃ W : Finset (Fin L), PKOutputs.IsInterval W ∧ Disjoint (jumpHull actual.toL cells g p) (QPBXT.img W) ∧
    ∀ b, QPBXEncG.atP actual.toL p = some b → ∀ x : Fin L, (x.val : ℤ) ∈ QPBXEncF.usubF b →
      x ∉ W → ResetAt actual g pl p x

/-- Some site actually charged here has an earlier reset at a nested
connector. A single jump with no such site is paid by the packing theorem. -/
def Recharged (B : Finset (List ℕ)) (p : List ℕ) : Prop :=
  ∃ r ∈ B, r <+: p ∧ r ≠ p ∧ ∃ x : Fin L,
    (x.val : ℤ) ∈ jumpSites actual.toL cells g p ∧ ResetAt actual g pl r x

theorem recharged {B : Finset (List ℕ)} {p r : List ℕ}
    (hr : r ∈ B) (he : r <+: p) (hne : r ≠ p)
    (h : Protected actual cells g pl r)
    (ht : ∃ a, QPBXEncG.atP actual.toL r = some a)
    (hd : ¬Disjoint (jumpHull actual.toL cells g r) (jumpHull actual.toL cells g p)) :
    Recharged actual cells g pl B p := by
  obtain ⟨W,hw,hs,hx⟩ := h
  obtain ⟨a,ha⟩ := ht
  have hsub : jumpSites actual.toL cells g p ⊆ QPBXEncF.usubF a := by
    obtain ⟨l,rfl⟩ := he
    unfold jumpSites
    rw [QPBXEncG.atP_append _ _ _ _ ha]
    cases hb : QPBXEncG.atP a l with
    | none => exact empty_subset _
    | some b => exact inter_subset_right.trans (tracked l a hb)
  have hn : ¬jumpSites actual.toL cells g p ⊆ QPBXT.img W := by
    intro hh
    apply hd
    rw [jump_hull actual.toL cells g p]
    exact disjoint_of_subset_right (hull_inside hw hh) hs
  obtain ⟨z,hz,hnz⟩ := not_subset.mp hn
  obtain ⟨x,_,rfl⟩ := QPBXBitsGeo.mem_img'.mp (QPBXEncFRec.usubF_sub a (hsub hz))
  exact ⟨r,hr,he,hne,x,hz,hx a ha x (hsub hz) (fun h => hnz (QPBXBitsGeo.mem_img'.mpr ⟨x,h,rfl⟩))⟩

private theorem actual_jump {a : QPBXTC.CLEx L} {pos : List ℕ} {u v : Config L}
    (hc : Connector a) (hp : QPBXEncG.atP root pos = some a.toL)
    (h : Witness a false (changeSet u v) (focus g pos) v v) :
    jumpSites root cells g pos = changeSet u v ∩ QPBXEncF.usubF a.toL := by
  have hh := jump_connector hc h.program (cells pos) (QPBXEncF.usubF root)
  simp only [jump,focus,List.append_nil,QPBXBitsGeo.img_empty,empty_union] at hh
  simp only [jumpSites,hp,hh]

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder} {j : ℕ}
local notation "F" => QXFinal3.F3g Crec P q

theorem protected_connector (hγ : (F).InRange γ) {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t))
      (QPBXTC.texShellAtC F γ ω L j i t))
    {σ : QPBXT.SInfo L} {c κ} {S₀ : Finset (Fin L)} {z₀ z₀' : Config L} {a : QPBXTC.CLEx L}
    {nums : Fin m → QPBXTC.NumD L} {S : Fin m → Finset (Fin L)} {z z' : Fin m → Config L}
    {as : Fin m → QPBXTC.CLEx L} {p : List ℕ} {o : Bool} {J : Finset ℤ} {u v : Config L}
    (ht : atC τ p = some (QPBXTC.CLEx.shell σ c κ S₀ z₀ z₀' a m nums S z z' as))
    (hs : Slots (.shell σ c κ S₀ z₀ z₀' a m nums S z z' as))
    (hc : Clipped pl (.shell σ c κ S₀ z₀ z₀' a m nums S z z' as))
    (h : Witness (.shell σ c κ S₀ z₀ z₀' a m nums S z z' as) o J (focus g p) u v)
    (ha : QPBXEncF.usubF a.toL ≠ ∅) (k : Fin m) (hb : Begins (as k).toL) :
    Protected τ cells g pl (p ++ [k.val+1]) := by
  have hp : QPBXEncG.atP τ.toL (p ++ [0,0]) = some a.toL := by
    rw [QPBXEncG.atP_append _ _ _ _ (shadow _ _ ht),QPBXTC.CLEx.toL,QPBXEncG.atP,QPBXEncG.atP,QPBXEncG.atP_nil]
  have hr : QPBXEncG.atP τ.toL (p ++ [k.val+1]) = some (as k).toL := by
    simp only [QPBXEncG.atP_append _ _ _ _ (shadow _ _ ht),QPBXTC.CLEx.toL,QPBXEncG.atP,k.isLt,↓reduceDIte,
      QPBXEncG.atP_nil]
  obtain ⟨d,hd,_,hk⟩ := h.2.2.2.2 k
  rw [focus_child] at hk
  have hclip := (hc.2 k).1
  obtain ⟨W,hw,hc,ht',hx⟩ := (hc.2 k).2 d hd
  refine ⟨W,hw,?_,?_⟩
  · rw [jump_hull,actual_jump _ cells g (hs.2.2 k).2.1 hr hk,hx]
    by_cases hn : QPBXEncF.usubF (as k).toL = ∅
    · simp only [hn,inter_empty,empty_sdiff,QREBGuide.hullI,Finset.not_nonempty_empty,↓reduceDIte,
        disjoint_empty_left]
    · have hne := no_cross hγ hf hτ hp hr (apart p k.val) hc hb ha hn
      exact separate hw (fun he => hne (he.trans (hull_mono inter_subset_right)))
  · intro b hbr x hxw hn
    rw [hr] at hbr
    cases hbr
    refine ⟨_,_,_,?_,(hs.2.2 k).2.2,hclip,ht' _ x hxw hn,hk⟩
    simp only [atC_append _ _ _ ht,atC,k.isLt,↓reduceDIte,atC_nil]

end QAEncoder.Launch
