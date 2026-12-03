#!/usr/bin/env python3
"""快速验收：独立见证、篡改反例、主张登记和基础覆盖回归（含第110—111轮）。"""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"


def run(*arguments: str) -> None:
    command = [sys.executable, *arguments]
    print("+", " ".join(command), flush=True)
    environment = os.environ.copy()
    existing = environment.get("PYTHONPATH")
    environment["PYTHONPATH"] = str(SRC) + (os.pathsep + existing if existing else "")
    subprocess.run(command, cwd=ROOT, check=True, env=environment)


def main() -> None:
    run("测试/只读验证.py", "见证/链族/extra-multiplicity.json")
    run("测试/只读验证.py", "见证/链族/m4-chain.json")
    run("测试/只读验证.py", "见证/链族/m3-chains.json")
    run("测试/只读NDN验证.py", "见证/坐标/ndn-coordinates.json")
    run("测试/只读NDN盈余验证.py", "见证/坐标/ndn-slack.json")
    run("测试/只读二行表验证.py", "见证/坐标/two-row.json")
    run("测试/只读末步运输验证.py", "见证/运输/terminal-transport.json")
    run("测试/只读山谷运输验证.py", "见证/运输/valley-transport.json")
    run("测试/只读闭包能量验证.py", "见证/运输/closure-energy.json")
    run("测试/只读提升运输验证.py", "见证/运输/promotion-transport.json")
    run("测试/只读覆盖提升验证.py", "见证/运输/promotion-covers.json")
    run("测试/只读返回缺陷验证.py", "见证/运输/return-defects.json")
    run("测试/只读缺陷对合验证.py", "见证/运输/defect-involution.json")
    run("测试/只读面积运输验证.py", "见证/运输/area-transport.json")
    run("测试/只读全局双射面积审计验证.py")
    run("测试/只读ASTB平衡面积验证.py")
    run("测试/只读二面体记录审计验证.py")
    run("测试/只读Bottom记录运输验证.py")
    run("测试/只读Rowvacuation二面体验证.py")
    run("测试/只读折叠Dinv反转验证.py")
    run("测试/只读分型Dinv面积一验证.py")
    run("测试/只读中心Dyck图格折叠验证.py")
    run("测试/只读Sylvester活动弦对合验证.py")
    run("测试/只读活动弦楼梯亏量验证.py")
    run("测试/只读活动弦共轭运输验证.py")
    run("测试/只读活动弦楼梯次运输验证.py")
    run("测试/只读目标尾部亏量纤维验证.py")
    run("测试/只读面积三亏量容量验证.py")
    run("测试/只读面积四递归容量验证.py")
    run("测试/只读面积四源递归提升验证.py")
    run("测试/只读面积四残余流自由度验证.py")
    run("测试/只读面积四残余来源障碍验证.py")
    run("测试/只读面积四结构三层扇验证.py")
    run("测试/只读共轭运输验证.py", "见证/运输/conjugated-transport.json")
    run("测试/只读单位覆盖冲突验证.py", "见证/运输/unit-cover-conflicts.json")
    run("测试/只读增广覆盖障碍验证.py", "见证/运输/augmented-cover-obstruction.json")
    run("测试/只读中心折叠与行运动验证.py", "见证/行运动/central-dynamics.json")
    run("测试/只读斜带轨道与精炼验证.py", "见证/行运动/band-refinement.json")
    run("测试/只读轴码与主轨道障碍验证.py", "见证/行运动/axis-lehmer.json")
    run("-m", "unittest", "discover", "-s", "测试", "-p", "test_*.py", "-v")
    run("测试/检查登记.py")
    run("src/typeb/chains/extra_multiplicity.py", "--verify", "见证/链族/extra-multiplicity.json")
    run("src/typeb/chains/m4_chain.py", "--verify", "见证/链族/m4-chain.json")
    run("src/typeb/chains/m3_chains.py", "--verify", "见证/链族/m3-chains.json")
    run("src/typeb/coordinates/ndn_coordinates.py", "--verify", "见证/坐标/ndn-coordinates.json")
    run("src/typeb/coordinates/ndn_slack.py", "--verify", "见证/坐标/ndn-slack.json")
    run("src/typeb/coordinates/two_row.py", "--verify", "见证/坐标/two-row.json")
    run("src/typeb/transport/terminal_transport.py", "--verify", "见证/运输/terminal-transport.json")
    run("src/typeb/transport/valley_transport.py", "--verify", "见证/运输/valley-transport.json")
    run("src/typeb/transport/closure_energy.py", "--verify", "见证/运输/closure-energy.json")
    run("src/typeb/transport/promotion_transport.py", "--verify", "见证/运输/promotion-transport.json")
    run("src/typeb/transport/promotion_covers.py", "--verify", "见证/运输/promotion-covers.json")
    run("src/typeb/transport/return_defects.py", "--verify", "见证/运输/return-defects.json")
    run("src/typeb/transport/defect_involution.py", "--verify", "见证/运输/defect-involution.json")
    run("src/typeb/transport/area_transport.py", "--verify", "见证/运输/area-transport.json")
    run("src/typeb/transport/global_bijection_area_audit.py", "--verify", "--output", "见证/运输/global-bijection-area-audit.json")
    run("src/typeb/transport/astb_balanced_area.py", "--verify", "--output", "见证/运输/astb-balanced-area.json")
    run("src/typeb/transport/astb_dihedral_record_audit.py", "--verify", "--output", "见证/运输/astb-dihedral-record-audit.json")
    run("src/typeb/transport/astb_bottom_record_transport.py", "--verify", "--output", "见证/运输/astb-bottom-record-transport.json")
    run("src/typeb/transport/rowvacuation_dihedral_obstruction.py", "--verify")
    run("src/typeb/transport/folded_dinv_reversal_obstruction.py", "--verify")
    run("src/typeb/transport/typed_dinv_fiber_obstruction.py", "--verify")
    run("src/typeb/transport/central_dyck_cell_fold.py", "--verify")
    run("src/typeb/rowmotion/sylvester_active_mate_obstruction.py", "--verify")
    run("src/typeb/rowmotion/active_staircase_deficit_obstruction.py", "--verify")
    run("src/typeb/rowmotion/active_conjugate_transport_obstruction.py", "--verify")
    run("src/typeb/rowmotion/active_staircase_degree_obstruction.py", "--verify")
    run("src/typeb/rowmotion/target_tail_deficit_fibers.py", "--verify")
    run("src/typeb/rowmotion/area_three_deficit_capacity.py", "--verify")
    run("src/typeb/rowmotion/area_four_recursive_cliff.py", "--verify")
    run("src/typeb/rowmotion/area_four_recursive_lift.py", "--verify")
    run("src/typeb/rowmotion/area_four_residual_flow_freedom.py", "--verify")
    run("src/typeb/rowmotion/area_four_residual_origin.py", "--verify")
    run("src/typeb/rowmotion/area_four_structural_fan.py", "--verify")
    run("src/typeb/transport/conjugated_transport.py", "--verify", "见证/运输/conjugated-transport.json")
    run("src/typeb/transport/unit_cover_conflicts.py", "--verify", "见证/运输/unit-cover-conflicts.json")
    run("src/typeb/transport/augmented_cover_obstruction.py", "--verify", "见证/运输/augmented-cover-obstruction.json")
    run("src/typeb/rowmotion/central_dynamics.py", "--verify", "见证/行运动/central-dynamics.json")
    run("src/typeb/rowmotion/band_refinement.py", "--verify", "见证/行运动/band-refinement.json")
    run("src/typeb/rowmotion/axis_lehmer.py", "--verify", "见证/行运动/axis-lehmer.json")
    run("src/typeb/rowmotion/band_detour.py", "--verify", "见证/行运动/band-detour.json")
    run("src/typeb/rowmotion/orbit_fidelity.py", "--verify", "见证/行运动/orbit-fidelity.json")
    run("src/typeb/rowmotion/singleton_orbit.py", "--verify", "见证/行运动/singleton-orbit.json")
    run("src/typeb/rowmotion/orbit_transport.py", "--verify", "见证/行运动/orbit-transport.json")
    run("src/typeb/rowmotion/terminal_shadow.py", "--verify", "见证/行运动/terminal-shadow.json")
    run("src/typeb/rowmotion/half_poset_extension.py", "--verify", "见证/行运动/half-poset-extension.json")
    run("src/typeb/rowmotion/induced_path_cover.py", "--verify", "见证/行运动/induced-path-cover.json")
    run("src/typeb/core/research.py", "covers", "--polynomials", "data/polynomials.json", "--n", "4")
    print("快速检查全部通过；完整历史回归仍见 文档/复现.md。")


if __name__ == "__main__":
    main()
