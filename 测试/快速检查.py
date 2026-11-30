#!/usr/bin/env python3
"""快速验收：独立见证、篡改反例、主张登记和基础覆盖回归。"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def run(*arguments: str) -> None:
    command = [sys.executable, *arguments]
    print("+", " ".join(command), flush=True)
    subprocess.run(command, cwd=ROOT, check=True)


def main() -> None:
    run("测试/只读验证.py", "extra-multiplicity.json")
    run("测试/只读验证.py", "m4-chain.json")
    run("测试/只读验证.py", "m3-chains.json")
    run("测试/只读NDN验证.py", "ndn-coordinates.json")
    run("测试/只读NDN盈余验证.py", "ndn-slack.json")
    run("测试/只读二行表验证.py", "two-row.json")
    run("测试/只读末步运输验证.py", "terminal-transport.json")
    run("测试/只读山谷运输验证.py", "valley-transport.json")
    run("测试/只读闭包能量验证.py", "closure-energy.json")
    run("测试/只读提升运输验证.py", "promotion-transport.json")
    run("测试/只读覆盖提升验证.py", "promotion-covers.json")
    run("测试/只读返回缺陷验证.py", "return-defects.json")
    run("测试/只读缺陷对合验证.py", "defect-involution.json")
    run("测试/只读面积运输验证.py", "area-transport.json")
    run("测试/只读共轭运输验证.py", "conjugated-transport.json")
    run("测试/只读单位覆盖冲突验证.py", "unit-cover-conflicts.json")
    run("测试/只读增广覆盖障碍验证.py", "augmented-cover-obstruction.json")
    run("测试/只读中心折叠与行运动验证.py", "central-dynamics.json")
    run("测试/只读斜带轨道与精炼验证.py", "band-refinement.json")
    run("测试/只读轴码与主轨道障碍验证.py", "axis-lehmer.json")
    run("-m", "unittest", "discover", "-s", "测试", "-p", "test_*.py", "-v")
    run("测试/检查登记.py")
    run("extra_multiplicity.py", "--verify", "extra-multiplicity.json")
    run("m4_chain.py", "--verify", "m4-chain.json")
    run("m3_chains.py", "--verify", "m3-chains.json")
    run("ndn_coordinates.py", "--verify", "ndn-coordinates.json")
    run("ndn_slack.py", "--verify", "ndn-slack.json")
    run("two_row.py", "--verify", "two-row.json")
    run("terminal_transport.py", "--verify", "terminal-transport.json")
    run("valley_transport.py", "--verify", "valley-transport.json")
    run("closure_energy.py", "--verify", "closure-energy.json")
    run("promotion_transport.py", "--verify", "promotion-transport.json")
    run("promotion_covers.py", "--verify", "promotion-covers.json")
    run("return_defects.py", "--verify", "return-defects.json")
    run("defect_involution.py", "--verify", "defect-involution.json")
    run("area_transport.py", "--verify", "area-transport.json")
    run("conjugated_transport.py", "--verify", "conjugated-transport.json")
    run("unit_cover_conflicts.py", "--verify", "unit-cover-conflicts.json")
    run("augmented_cover_obstruction.py", "--verify", "augmented-cover-obstruction.json")
    run("central_dynamics.py", "--verify", "central-dynamics.json")
    run("band_refinement.py", "--verify", "band-refinement.json")
    run("axis_lehmer.py", "--verify", "axis-lehmer.json")
    run("band_detour.py", "--verify", "band-detour.json")
    run("orbit_fidelity.py", "--verify", "orbit-fidelity.json")
    run("singleton_orbit.py", "--verify", "singleton-orbit.json")
    run("orbit_transport.py", "--verify", "orbit-transport.json")
    run("terminal_shadow.py", "--verify", "terminal-shadow.json")
    run("half_poset_extension.py", "--verify", "half-poset-extension.json")
    run("induced_path_cover.py", "--verify", "induced-path-cover.json")
    run("research.py", "covers", "--polynomials", "data/polynomials.json", "--n", "4")
    print("快速检查全部通过；完整历史回归仍见 文档/复现.md。")


if __name__ == "__main__":
    main()
