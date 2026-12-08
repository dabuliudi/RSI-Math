"""论文池：等待体检的 arXiv 论文，一篇一个文件 forge/data/pool/<编号>.json。

谁都可以往池里加论文（`forge pool add`，再开数据 PR）。加之前先查三处，做过的不收：
1. 池里已经有了（别人已经加过）；
2. 本项目已经体检过（forge/data/papers/<编号>.json 存在）；
3. DeepMind formal-papers 已经整篇形式化过（github.com/google-deepmind/formal-papers-<年份>/arxiv/<编号>）。
一篇一个文件，两个人在不同 PR 里加同一篇会在同一路径上冲突，重复在合并时就能看出来。
"""
import getpass
import json
import os
import re
import subprocess
import time
import urllib.error
import urllib.request

from .leanrun import DATA

POOL = DATA / 'pool'
PAPERS = DATA / 'papers'
ARXIV_ID = re.compile(r'(\d{4}\.\d{4,5})(v\d+)?')


def normalise(ref):
    """arXiv 编号或链接 → 不带版本号的编号。认不出的抛 ValueError。"""
    text = ref.strip().removeprefix('arXiv:').removeprefix('arxiv:')
    match = re.fullmatch(r'(?:https?://)?(?:www\.)?arxiv\.org/(?:abs|pdf|html)/' + ARXIV_ID.pattern + r'(?:\.pdf)?/?', text) \
        or re.fullmatch(ARXIV_ID.pattern, text)
    if not match:
        raise ValueError(f'不是 arXiv 编号或链接：{ref}（只收 2007 年以后的新式编号，如 2611.07141）')
    return match.group(1)


def deepmind_url(paper):
    return f'https://github.com/google-deepmind/formal-papers-20{paper[:2]}/tree/main/arxiv/{paper}'


def in_deepmind(paper):
    """True / False；网络或额度出错返回 None（查不了）。"""
    url = f'https://api.github.com/repos/google-deepmind/formal-papers-20{paper[:2]}/contents/arxiv/{paper}'
    headers = {'User-Agent': 'forge-paper-pool/0.1', 'Accept': 'application/vnd.github+json'}
    if os.environ.get('GITHUB_TOKEN'):
        headers['Authorization'] = f'Bearer {os.environ["GITHUB_TOKEN"]}'
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=20):
            return True
    except urllib.error.HTTPError as error:
        return False if error.code == 404 else None
    except Exception:  # noqa: BLE001 - 断网、超时
        return None


def _who():
    try:
        name = subprocess.run(['git', 'config', 'user.name'], capture_output=True, text=True, timeout=5).stdout.strip()
    except Exception:  # noqa: BLE001
        name = ''
    return name or getpass.getuser()


def done_by(paper):
    """这篇已经有人做过就返回原因，否则 None。"""
    entry = POOL / f'{paper}.json'
    if entry.exists():
        record = json.loads(entry.read_text(encoding='utf-8'))
        return dict(reason='in_pool', detail=f'{record.get("by", "有人")} 在 {record.get("added_at", "?")[:10]} 已加入论文池')
    if any(PAPERS.glob(f'{paper}.json')) or any(PAPERS.glob(f'{paper}v*.json')):
        return dict(reason='audited', detail=f'本项目已体检过，见 forge/data/papers/{paper}.json')
    return None


def add(ref, note='', by=None, check_remote=True):
    try:
        paper = normalise(ref)
    except ValueError as error:
        return dict(ok=False, ref=ref, reason='bad_id', detail=str(error))
    done = done_by(paper)
    if done:
        return dict(ok=False, paper=paper, **done)
    remote = in_deepmind(paper) if check_remote else None
    if remote:
        return dict(ok=False, paper=paper, reason='deepmind',
                    detail=f'DeepMind formal-papers 已整篇形式化：{deepmind_url(paper)}')
    record = dict(arxiv=paper, url=f'https://arxiv.org/abs/{paper}', by=by or _who(),
                  added_at=time.strftime('%Y-%m-%dT%H:%M:%S%z'), note=note,
                  deepmind_checked=remote is not None if check_remote else False)
    POOL.mkdir(parents=True, exist_ok=True)
    (POOL / f'{paper}.json').write_text(json.dumps(record, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    out = dict(ok=True, paper=paper, record=record)
    if not record['deepmind_checked']:
        out['warning'] = '没查到 DeepMind formal-papers（断网或 GitHub 限流），已照常加入；可设 GITHUB_TOKEN 后重查'
    return out


def entries(status=None):
    """池里的论文；status 为 queued（还没体检）或 audited（已有命题清单）时只列这一类。"""
    rows = []
    for path in sorted(POOL.glob('*.json')):
        record = json.loads(path.read_text(encoding='utf-8'))
        record['status'] = 'audited' if (PAPERS / f'{record["arxiv"]}.json').exists() else 'queued'
        if status in (None, record['status']):
            rows.append(record)
    return rows


def remove(ref):
    try:
        paper = normalise(ref)
    except ValueError as error:
        return dict(ok=False, ref=ref, reason='bad_id', detail=str(error))
    entry = POOL / f'{paper}.json'
    if not entry.exists():
        return dict(ok=False, paper=paper, reason='not_in_pool')
    entry.unlink()
    return dict(ok=True, paper=paper)
