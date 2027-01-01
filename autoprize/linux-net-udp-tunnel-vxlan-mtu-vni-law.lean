/-
  AutoPrize (autoprize.org), problem linux-net-udp-tunnel-vxlan-mtu-vni-law
  Accepted 2026-12-30, proof id 59597, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | apply And.intro | intro _)
  · (simp_all [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]; done)
  · (simp [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]; done)
  · (simp_all [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]; omega)
  · (simp_all [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]; omega)
  · grind [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]
  · grind [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]
  · grind [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]
  · grind [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]
  · grind [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]
  · ((rename_i a b h; induction a) <;> first | done | assumption | omega | grind [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6] | (simp_all [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]; done) | (simp_all [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]; omega) | grind (splits := 20) [Option.isSome, VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6, cases OuterFamily])
  · grind [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]
  · grind [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]
  · grind [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]
  · grind [VXLAN_VNI_MAX, VXLAN_HDR_LEN, UDP_HDR_LEN, IPV4_HDR_LEN, IPV6_HDR_LEN, VXLAN_I_FLAG, outerHdrOverhead, effectiveInnerMtu, packVxlanVni, unpackVxlanVni, encapFrame, decapPacket, wCfg4A, wCfg4B, wCfg6, wFrame4, wFrame4Big, wFrame6]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
