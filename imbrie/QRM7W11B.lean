import imbrie.QRM7BC
import imbrie.QRM7LL
import imbrie.QRM7W11
import imbrie.PPDefs
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QRL6

/-! # QRM7W11B: `W11InsideStop` at `zsQ₀`, from S1 (`QRM7LL`) and S2 (`QRM7BC`)

`w11InsideStop_zsQ₀ : W11InsideStop (F3g Crec P qStar) γ (zsQ₀ Crec P γ) cut`
for every cut family.

Proof. A tagged non-root node `x` has a position `[0,0] ++ q` with `ShO (rootE …) [] q x.1`
(`QRL6G.tagPF_shO`). By S1 (`ll_below_cells`) the root cells of the leaves below `q ++ [0]` lie in `ρ '' A` with
`A` a set of footprint sites of `x.1`. If the whole footprint lies in `InCell b` (`b = b*`), every site of `A`
has the root cell of `b.B.lo` (S2, `birthCellR_F3g`), so the leaves below `q ++ [0]` have one root cell:
`OneCell`, the first disjunct of `StopClass23`, i.e. `StopAt (q ++ [0])`, i.e. `zsStop₀`.

No hypothesis beyond the frozen parameters (clip-to-Λ repair: `birthCellR_F3g` is for sites `y < L`, and the
footprint sites `a ∈ A` are `Fin L`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QPT2Cover QPBXT QPBXTCStop QXFinal3

namespace QRM7

open PP QPBXTCCertYC QPBXTCCls QPClsWin QRL6

section W11R
variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

theorem w11_ivOf_hi_lt {L : ℕ} (hL : 0 < L) (W : Finset (Fin L)) : (QPBXT.ivOf W).hi < (L : ℤ) := by
  unfold QPBXT.ivOf
  split_ifs with h
  · show (((W.max' h : Fin L) : ℕ) : ℤ) < (L : ℤ)
    exact_mod_cast (W.max' h).isLt
  · show (0 : ℤ) < (L : ℤ)
    exact_mod_cast hL

theorem w11_sinfo_wins_lt {L : ℕ} (hL : 0 < L) (σ : SInfo L) (hσ : ∃ P j Y i t, σ = sinfo P j Y i t) :
    ∀ I ∈ σ.wins, I.hi < (L : ℤ) := by
  obtain ⟨P, j, Y, i, t, rfl⟩ := hσ
  intro I hI
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hI
  exact w11_ivOf_hi_lt hL _

theorem w11Range_F3g (cut : CutFam (F3g Crec P q) γ) : W11Range (F3g Crec P q) γ cut := by
  intro L ω j i t hf τ hτ hne x hx y hy
  obtain ⟨z, hz⟩ := hf.2.1
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hz.1
  have hclt := QPBXTCStruct.clt_root (F3g Crec P q) γ ω L (cut L ω j i t) j i t τ hτ
  have hall : QPBXTCRows.CAll (fun σ : SInfo L => ∀ I ∈ σ.wins, I.hi < (L : ℤ)) τ :=
    QPBXTCSel.cAll_of_clt (Sh := QPBXTCStruct.RunSh (F3g Crec P q) γ ω L) (fun σ κ0 n nums h => by
      obtain ⟨j', i', t', rfl, -⟩ := h
      exact w11_sinfo_wins_lt hL _ ⟨_, _, _, _, _, rfl⟩) τ hclt
  have hx' : x ∈ tagged (plusRun (F3g Crec P q) γ ω L) (QPT2RL.actRow (F3g Crec P q) γ L ω) (QPBXTC.CLEx.toL τ) := hx
  obtain ⟨p, hp, he⟩ := mem_tagged hx'
  have := (QPBXTCRows.shellRows_toL _ _ _ τ hall p hp).1
  rw [he] at this
  obtain ⟨I, hI, hyI⟩ := hy
  exact lt_of_le_of_lt hyI.2 (this I hI)

end W11R

section Main
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}

/-- **`W11InsideStop` at `zsQ₀`** (any cut family), unconditional (clip-to-Λ). -/
theorem w11InsideStop_zsQ₀ (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (cut : CutFam (F3g Crec P QUConst.qStar) γ) :
    W11InsideStop (F3g Crec P QUConst.qStar) γ (QRL6V2.zsQ₀ Crec P γ) cut := by
  intro L ω j i t hf τ hτ hne x hx hr hp b hb hin
  have hl := QXFinal.legal_X P.densityBound hγ
  have hmap : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).map Prod.snd =
      tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ :=
    QRL6F.pfTagP_map_snd _ _ τ []
  have hx0 := hx
  rw [← hmap] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨q, -, hs⟩ := QRL6G.tagPF_shO hτ he hr
  obtain ⟨A, hA, hc⟩ := ll_below_cells hl hf.1 hs
  have hbH : b ∈ histF (F3g Crec P QUConst.qStar) γ L ω j i := by
    have := bstar_mem hb
    unfold selCores at this
    exact (List.mem_filter.mp this).1
  have hone : QUY1Sharp.OneCell (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i)
      (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j)) (q ++ [0]) := by
    unfold QUY1Sharp.OneCell
    refine (Finset.card_le_card (hc _)).trans ?_
    refine (Finset.card_le_one.2 fun u hu v hv => ?_)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hv
    have hF : ∀ a ∈ A, FootN e.2.1 (a : ℤ) := fun a ha => by
      exact hA a ha
    have hFl : ∀ a ∈ A, (a : ℤ) < (L : ℤ) := fun a ha =>
      w11Range_F3g (Crec := Crec) (P := P) (q := QUConst.qStar) (γ := γ) cut L ω j i t hf τ hτ hne
        _ hx0 _ (hF a ha)
    have h1 := birthCellR_F3g hγ L ω j i t hf b hbH (a : ℤ) (hin _ (hF a ha)) (hFl a ha)
    have h2 := birthCellR_F3g hγ L ω j i t hf b hbH (a' : ℤ) (hin _ (hF a' ha')) (hFl a' ha')
    simp only [Int.toNat_natCast] at h1 h2
    rw [h1, h2]
  exact ⟨q, hs, Or.inl hone⟩

end Main

end QRM7
